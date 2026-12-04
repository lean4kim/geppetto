/-
  GeppettoExamples.Amm
  Constant-product AMM (`x * y = k`) using Geppetto PDA, System, and SPL Token CPI primitives:
    - tag 0: Initialize(feeBps: u64, bump: u8) — creates `pool` PDA ["pool", mintA, mintB, bump]
    - tag 1: Deposit(amountA: u64, amountB: u64, minLp: u64) — transfers A & B, mints LP
    - tag 2: Swap(amountIn: u64, minOut: u64, aToB: u8) — constant-product swap with fee
    - tag 3: Withdraw(lpAmount: u64, minA: u64, minB: u64) — burns LP, withdraws A & B
-/
import Geppetto

namespace GeppettoExamples.Amm

open LeanSVM
open Geppetto

def POOL_DISC : UInt64 := 0x4c4f4f504d4d4101 -- "\x01AMMPOOL"
def POOL_SIZE : UInt64 := 120

def OFF_DISC    : UInt64 := 0
def OFF_MINT_A  : UInt64 := 8
def OFF_MINT_B  : UInt64 := 40
def OFF_LP_MINT : UInt64 := 72
def OFF_FEE_BPS : UInt64 := 104
def OFF_BUMP    : UInt64 := 112

/-- Write `"pool"` (4 bytes) at `ptr`. -/
@[inline] def writePoolTag (ptr : Ptr) : SolanaM Unit :=
  rawStoreU32 ptr 0x6c6f6f70 -- "pool"

/-- Build 4-seed `SolSignerSeedsC` `["pool", mintAKeyPtr, mintBKeyPtr, [bump]]` in `sbuf` (104B). -/
@[noinline] def writePoolSigner
    (sbuf mintAKeyPtr mintBKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  -- sbuf[0..4]: "pool", sbuf[4]: bump, sbuf[8..72]: 4*16 seedsArr, sbuf[72..88]: signersArr
  writePoolTag sbuf
  rawStoreU8 (sbuf + 4) bump
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 72
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  4
  storeU64 seedsArr 16 mintAKeyPtr
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 mintBKeyPtr
  storeU64 seedsArr 40 32
  storeU64 seedsArr 48 (sbuf + 4)
  storeU64 seedsArr 56 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 4
  return signersArr

private theorem ui64_sub_one_lt {x : UInt64} (h : ¬(x == 0) = true) : (x - 1).toNat < x.toNat := by
  have hx0 : x ≠ 0 := fun h0 => by subst h0; simp at h
  have hpos : x.toNat ≠ 0 := fun h0 => by
    apply hx0
    cases x with | ofBitVec bv =>
      congr 1; exact BitVec.eq_of_toNat_eq (by simpa using h0)
  have hle : (1 : UInt64) ≤ x := UInt64.le_iff_toBitVec_le.mpr (BitVec.le_def.mpr (by change 1 ≤ x.toNat; omega))
  rw [UInt64.toNat_sub_of_le x 1 hle]
  change x.toNat - 1 < x.toNat
  omega

/-- 128-bit by 64-bit long division step for `0 < hi < d`. -/
def div128Loop (step : UInt64) (hi lo d q : UInt64) : UInt64 :=
  if step == 0 then q
  else
    let topBit := hi >>> 63
    let hi' := (hi <<< 1) ||| (lo >>> 63)
    let lo' := lo <<< 1
    let q'  := q <<< 1
    if topBit != 0 || hi' >= d then
      div128Loop (step - 1) (hi' - d) lo' d (q' ||| 1)
    else
      div128Loop (step - 1) hi' lo' d q'
termination_by step.toNat
decreasing_by all_goals exact ui64_sub_one_lt (fun h0 => by simp_all)

/-- Exact `(a * b) / d` using 128-bit intermediate `(hi, lo)` without overflow. -/
@[noinline] def mulDiv64 (a b d : UInt64) : SolanaM UInt64 := do
  Geppetto.require (d > 0) ProgramError.arithmeticOverflow
  let aLo := a &&& 0xffffffff
  let aHi := a >>> 32
  let bLo := b &&& 0xffffffff
  let bHi := b >>> 32
  let p0  := aLo * bLo
  let p1  := aLo * bHi
  let p2  := aHi * bLo
  let p3  := aHi * bHi
  let mask32 : UInt64 := 0xffffffff
  let mid := (p0 >>> 32) + (p1 &&& mask32) + (p2 &&& mask32)
  let lo  := (p0 &&& mask32) ||| (mid <<< 32)
  let hi  := p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)
  if hi == 0 then
    return lo / d
  else do
    Geppetto.require (hi < d) ProgramError.arithmeticOverflow
    return div128Loop 64 hi lo d 0

/-- Integer square root `floor(sqrt(x))` via Newton's method for `x : UInt64`. -/
def isqrtLoop (n x prev : UInt64) (fuel : UInt64) : UInt64 :=
  if fuel == 0 || x >= prev then prev
  else
    let next := (x + n / x) >>> 1
    isqrtLoop n next x (fuel - 1)
termination_by fuel.toNat
decreasing_by all_goals exact ui64_sub_one_lt (fun h0 => by simp_all)

@[noinline] def isqrt64 (n : UInt64) : UInt64 :=
  if n == 0 then 0
  else if n < 4 then 1
  else
    let init := (n >>> 1) + 1
    let x1   := (init + n / init) >>> 1
    isqrtLoop n x1 init 64

/-- Checked 64-bit multiplication `a * b`. -/
@[inline] def checkedMul64 (a b : UInt64) : SolanaM UInt64 := do
  if a == 0 || b == 0 then return 0
  else do
    let res := a * b
    Geppetto.require (res / a == b) ProgramError.arithmeticOverflow
    return res

/-- Verify pool state header and that `mintA`, `mintB`, `lpMint` match stored keys. -/
@[noinline] def verifyPoolAccounts
    (pool mintA mintB lpMint : AccountView) (progId : Ptr) : SolanaM Unit := do
  Geppetto.AccountView.requireOwner pool progId
  Geppetto.AccountView.requireDataLen pool POOL_SIZE
  let disc ← LeanSVM.AccountView.readDataU64 pool OFF_DISC
  Geppetto.require (disc == POOL_DISC) ProgramError.invalidAccountData
  let okA ← pubkeyEq (LeanSVM.AccountView.dataPtr pool + OFF_MINT_A) (LeanSVM.AccountView.keyPtr mintA)
  Geppetto.require okA ProgramError.invalidAccountData
  let okB ← pubkeyEq (LeanSVM.AccountView.dataPtr pool + OFF_MINT_B) (LeanSVM.AccountView.keyPtr mintB)
  Geppetto.require okB ProgramError.invalidAccountData
  let okLp ← pubkeyEq (LeanSVM.AccountView.dataPtr pool + OFF_LP_MINT) (LeanSVM.AccountView.keyPtr lpMint)
  Geppetto.require okLp ProgramError.invalidAccountData

@[noinline] def handleInitialize (input : Ptr) (payloadPtr payloadLen : UInt64) (progId : Ptr) :
    SolanaM Unit := do
  -- Accounts: [payer(0), pool(1), mintA(2), mintB(3), lpMint(4), vaultA(5), vaultB(6), sysProg(7)]
  let (payer, pool, mintA, mintB, lpMint, vaultA, vaultB, sysProg, _ix, _) ←
    Input.parseStrict8 input ProgramError.invalidAccountData
  Geppetto.AccountView.requireSigner payer
  Geppetto.AccountView.requireWritable payer
  Geppetto.AccountView.requireWritable pool
  Geppetto.AccountView.requireEmpty pool
  Geppetto.AccountView.requireMinDataLen mintA Geppetto.Token.MINT_LEN
  Geppetto.AccountView.requireMinDataLen mintB Geppetto.Token.MINT_LEN
  Geppetto.AccountView.requireMinDataLen lpMint Geppetto.Token.MINT_LEN
  Geppetto.AccountView.requireMinDataLen vaultA Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.AccountView.requireMinDataLen vaultB Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.System.checkProgram sysProg
  let (feeBps, off1) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  let (bump, _) ← Geppetto.Slice.readU8 payloadPtr payloadLen off1
  Geppetto.require (feeBps < 10000) ProgramError.invalidInstructionData
  let mDiff ← pubkeyEq (LeanSVM.AccountView.keyPtr mintA) (LeanSVM.AccountView.keyPtr mintB)
  Geppetto.require (!mDiff) ProgramError.invalidAccountData
  -- Verify pool PDA: ["pool", mintA, mintB, [bump]]
  let tagBuf ← stackAlloc 8
  writePoolTag tagBuf
  Geppetto.Pda.requirePda3 (LeanSVM.AccountView.keyPtr pool) progId
    tagBuf 4 (LeanSVM.AccountView.keyPtr mintA) 32 (LeanSVM.AccountView.keyPtr mintB) 32 bump
  let sbuf ← stackAlloc 96
  let signersArr ← writePoolSigner sbuf (LeanSVM.AccountView.keyPtr mintA) (LeanSVM.AccountView.keyPtr mintB) bump
  Geppetto.System.createPdaAccount sysProg payer pool progId POOL_SIZE signersArr 1
  LeanSVM.AccountView.writeDataU64 pool OFF_DISC POOL_DISC
  pubkeyCopy (LeanSVM.AccountView.dataPtr pool + OFF_MINT_A) (LeanSVM.AccountView.keyPtr mintA)
  pubkeyCopy (LeanSVM.AccountView.dataPtr pool + OFF_MINT_B) (LeanSVM.AccountView.keyPtr mintB)
  pubkeyCopy (LeanSVM.AccountView.dataPtr pool + OFF_LP_MINT) (LeanSVM.AccountView.keyPtr lpMint)
  LeanSVM.AccountView.writeDataU64 pool OFF_FEE_BPS feeBps
  LeanSVM.AccountView.writeDataU8 pool OFF_BUMP bump

@[noinline] def handleDeposit (input : Ptr) (payloadPtr payloadLen : UInt64) (progId : Ptr) :
    SolanaM Unit := do
  -- Accounts: [user(0), pool(1), mintA(2), mintB(3), lpMint(4), vaultA(5), vaultB(6),
  --            userAtaA(7), userAtaB(8), userLpAta(9), tokProg(10)]
  let n ← Input.numAccounts input
  Geppetto.require (n >= 11) ProgramError.notEnoughAccountKeys
  let user := Input.firstAccount input
  let pool ← LeanSVM.AccountView.nextCursor user
  let mintA ← LeanSVM.AccountView.nextCursor pool
  let mintB ← LeanSVM.AccountView.nextCursor mintA
  let lpMint ← LeanSVM.AccountView.nextCursor mintB
  let vaultA ← LeanSVM.AccountView.nextCursor lpMint
  let vaultB ← LeanSVM.AccountView.nextCursor vaultA
  let userAtaA ← LeanSVM.AccountView.nextCursor vaultB
  let userAtaB ← LeanSVM.AccountView.nextCursor userAtaA
  let userLpAta ← LeanSVM.AccountView.nextCursor userAtaB
  let tokProg ← LeanSVM.AccountView.nextCursor userLpAta
  Geppetto.AccountView.requireNonDup user
  Geppetto.AccountView.requireNonDup pool
  Geppetto.AccountView.requireNonDup mintA
  Geppetto.AccountView.requireNonDup mintB
  Geppetto.AccountView.requireNonDup lpMint
  Geppetto.AccountView.requireNonDup vaultA
  Geppetto.AccountView.requireNonDup vaultB
  Geppetto.AccountView.requireNonDup userAtaA
  Geppetto.AccountView.requireNonDup userAtaB
  Geppetto.AccountView.requireNonDup userLpAta
  Geppetto.AccountView.requireNonDup tokProg
  Geppetto.AccountView.requireSigner user
  Geppetto.Token.checkProgramOr2022 tokProg
  verifyPoolAccounts pool mintA mintB lpMint progId
  Geppetto.AccountView.requireWritable lpMint
  Geppetto.AccountView.requireWritable vaultA
  Geppetto.AccountView.requireWritable vaultB
  Geppetto.AccountView.requireWritable userAtaA
  Geppetto.AccountView.requireWritable userAtaB
  Geppetto.AccountView.requireWritable userLpAta
  Geppetto.AccountView.requireMinDataLen mintA Geppetto.Token.MINT_LEN
  Geppetto.AccountView.requireMinDataLen mintB Geppetto.Token.MINT_LEN
  Geppetto.AccountView.requireMinDataLen lpMint Geppetto.Token.MINT_LEN
  Geppetto.AccountView.requireMinDataLen vaultA Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.AccountView.requireMinDataLen vaultB Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.AccountView.requireMinDataLen userAtaA Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.AccountView.requireMinDataLen userAtaB Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.AccountView.requireMinDataLen userLpAta Geppetto.Token.TOKEN_ACCOUNT_LEN
  let (amountA, off1) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  let (amountB, off2) ← Geppetto.Slice.readU64 payloadPtr payloadLen off1
  let (minLp, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen off2
  Geppetto.require (amountA > 0 && amountB > 0) ProgramError.invalidInstructionData
  let resA ← Geppetto.Token.accountAmount vaultA
  let resB ← Geppetto.Token.accountAmount vaultB
  let lpSupply ← Geppetto.Token.mintSupply lpMint
  let lpToMint : UInt64 ← if lpSupply == 0 then do
    let prod ← checkedMul64 amountA amountB
    pure (isqrt64 prod)
  else do
    Geppetto.require (resA > 0 && resB > 0) ProgramError.invalidAccountData
    let lpA ← mulDiv64 amountA lpSupply resA
    let lpB ← mulDiv64 amountB lpSupply resB
    pure (if lpA <= lpB then lpA else lpB)
  Geppetto.require (lpToMint >= minLp && lpToMint > 0) (ProgramError.custom 6002)
  let decA ← Geppetto.Token.mintDecimals mintA
  let decB ← Geppetto.Token.mintDecimals mintB
  Geppetto.Token.transferChecked tokProg userAtaA mintA vaultA user amountA decA
  Geppetto.Token.transferChecked tokProg userAtaB mintB vaultB user amountB decB
  let bump ← LeanSVM.AccountView.readDataU8 pool OFF_BUMP
  let sbuf ← stackAlloc 96
  let signersArr ← writePoolSigner sbuf (LeanSVM.AccountView.keyPtr mintA) (LeanSVM.AccountView.keyPtr mintB) bump
  Geppetto.Token.mintToExec tokProg lpMint userLpAta pool lpToMint signersArr 1

@[noinline] def handleSwap (input : Ptr) (payloadPtr payloadLen : UInt64) (progId : Ptr) :
    SolanaM Unit := do
  -- Accounts: [user(0), pool(1), mintA(2), mintB(3), vaultA(4), vaultB(5),
  --            userAtaA(6), userAtaB(7), tokProg(8)]
  let n ← Input.numAccounts input
  Geppetto.require (n >= 9) ProgramError.notEnoughAccountKeys
  let user := Input.firstAccount input
  let pool ← LeanSVM.AccountView.nextCursor user
  let mintA ← LeanSVM.AccountView.nextCursor pool
  let mintB ← LeanSVM.AccountView.nextCursor mintA
  let vaultA ← LeanSVM.AccountView.nextCursor mintB
  let vaultB ← LeanSVM.AccountView.nextCursor vaultA
  let userAtaA ← LeanSVM.AccountView.nextCursor vaultB
  let userAtaB ← LeanSVM.AccountView.nextCursor userAtaA
  let tokProg ← LeanSVM.AccountView.nextCursor userAtaB
  Geppetto.AccountView.requireNonDup user
  Geppetto.AccountView.requireNonDup pool
  Geppetto.AccountView.requireNonDup mintA
  Geppetto.AccountView.requireNonDup mintB
  Geppetto.AccountView.requireNonDup vaultA
  Geppetto.AccountView.requireNonDup vaultB
  Geppetto.AccountView.requireNonDup userAtaA
  Geppetto.AccountView.requireNonDup userAtaB
  Geppetto.AccountView.requireNonDup tokProg
  Geppetto.AccountView.requireSigner user
  Geppetto.Token.checkProgramOr2022 tokProg
  Geppetto.AccountView.requireOwner pool progId
  Geppetto.AccountView.requireDataLen pool POOL_SIZE
  let disc ← LeanSVM.AccountView.readDataU64 pool OFF_DISC
  Geppetto.require (disc == POOL_DISC) ProgramError.invalidAccountData
  let okA ← pubkeyEq (LeanSVM.AccountView.dataPtr pool + OFF_MINT_A) (LeanSVM.AccountView.keyPtr mintA)
  Geppetto.require okA ProgramError.invalidAccountData
  let okB ← pubkeyEq (LeanSVM.AccountView.dataPtr pool + OFF_MINT_B) (LeanSVM.AccountView.keyPtr mintB)
  Geppetto.require okB ProgramError.invalidAccountData
  Geppetto.AccountView.requireWritable vaultA
  Geppetto.AccountView.requireWritable vaultB
  Geppetto.AccountView.requireWritable userAtaA
  Geppetto.AccountView.requireWritable userAtaB
  Geppetto.AccountView.requireMinDataLen mintA Geppetto.Token.MINT_LEN
  Geppetto.AccountView.requireMinDataLen mintB Geppetto.Token.MINT_LEN
  Geppetto.AccountView.requireMinDataLen vaultA Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.AccountView.requireMinDataLen vaultB Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.AccountView.requireMinDataLen userAtaA Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.AccountView.requireMinDataLen userAtaB Geppetto.Token.TOKEN_ACCOUNT_LEN
  let (amountIn, off1) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  let (minOut, off2) ← Geppetto.Slice.readU64 payloadPtr payloadLen off1
  let (aToB, _) ← Geppetto.Slice.readU8 payloadPtr payloadLen off2
  Geppetto.require (amountIn > 0) ProgramError.invalidInstructionData
  let resA ← Geppetto.Token.accountAmount vaultA
  let resB ← Geppetto.Token.accountAmount vaultB
  Geppetto.require (resA > 0 && resB > 0) ProgramError.invalidAccountData
  let feeBps ← LeanSVM.AccountView.readDataU64 pool OFF_FEE_BPS
  let amountInNet ← mulDiv64 amountIn (10000 - feeBps) 10000
  let bump ← LeanSVM.AccountView.readDataU8 pool OFF_BUMP
  let sbuf ← stackAlloc 96
  let signersArr ← writePoolSigner sbuf (LeanSVM.AccountView.keyPtr mintA) (LeanSVM.AccountView.keyPtr mintB) bump
  let decA ← Geppetto.Token.mintDecimals mintA
  let decB ← Geppetto.Token.mintDecimals mintB
  if aToB != 0 then do
    let denom := resA + amountInNet
    Geppetto.require (denom >= resA) ProgramError.arithmeticOverflow
    let amountOut ← mulDiv64 amountInNet resB denom
    Geppetto.require (amountOut >= minOut && amountOut > 0 && amountOut < resB) (ProgramError.custom 6003)
    Geppetto.Token.transferChecked tokProg userAtaA mintA vaultA user amountIn decA
    Geppetto.Token.transferCheckedSigned tokProg vaultB mintB userAtaB pool amountOut decB signersArr 1
  else do
    let denom := resB + amountInNet
    Geppetto.require (denom >= resB) ProgramError.arithmeticOverflow
    let amountOut ← mulDiv64 amountInNet resA denom
    Geppetto.require (amountOut >= minOut && amountOut > 0 && amountOut < resA) (ProgramError.custom 6003)
    Geppetto.Token.transferChecked tokProg userAtaB mintB vaultB user amountIn decB
    Geppetto.Token.transferCheckedSigned tokProg vaultA mintA userAtaA pool amountOut decA signersArr 1

@[noinline] def handleWithdraw (input : Ptr) (payloadPtr payloadLen : UInt64) (progId : Ptr) :
    SolanaM Unit := do
  -- Accounts: [user(0), pool(1), mintA(2), mintB(3), lpMint(4), vaultA(5), vaultB(6),
  --            userAtaA(7), userAtaB(8), userLpAta(9), tokProg(10)]
  let n ← Input.numAccounts input
  Geppetto.require (n >= 11) ProgramError.notEnoughAccountKeys
  let user := Input.firstAccount input
  let pool ← LeanSVM.AccountView.nextCursor user
  let mintA ← LeanSVM.AccountView.nextCursor pool
  let mintB ← LeanSVM.AccountView.nextCursor mintA
  let lpMint ← LeanSVM.AccountView.nextCursor mintB
  let vaultA ← LeanSVM.AccountView.nextCursor lpMint
  let vaultB ← LeanSVM.AccountView.nextCursor vaultA
  let userAtaA ← LeanSVM.AccountView.nextCursor vaultB
  let userAtaB ← LeanSVM.AccountView.nextCursor userAtaA
  let userLpAta ← LeanSVM.AccountView.nextCursor userAtaB
  let tokProg ← LeanSVM.AccountView.nextCursor userLpAta
  Geppetto.AccountView.requireNonDup user
  Geppetto.AccountView.requireNonDup pool
  Geppetto.AccountView.requireNonDup mintA
  Geppetto.AccountView.requireNonDup mintB
  Geppetto.AccountView.requireNonDup lpMint
  Geppetto.AccountView.requireNonDup vaultA
  Geppetto.AccountView.requireNonDup vaultB
  Geppetto.AccountView.requireNonDup userAtaA
  Geppetto.AccountView.requireNonDup userAtaB
  Geppetto.AccountView.requireNonDup userLpAta
  Geppetto.AccountView.requireNonDup tokProg
  Geppetto.AccountView.requireSigner user
  Geppetto.Token.checkProgramOr2022 tokProg
  verifyPoolAccounts pool mintA mintB lpMint progId
  Geppetto.AccountView.requireWritable lpMint
  Geppetto.AccountView.requireWritable vaultA
  Geppetto.AccountView.requireWritable vaultB
  Geppetto.AccountView.requireWritable userAtaA
  Geppetto.AccountView.requireWritable userAtaB
  Geppetto.AccountView.requireWritable userLpAta
  Geppetto.AccountView.requireMinDataLen mintA Geppetto.Token.MINT_LEN
  Geppetto.AccountView.requireMinDataLen mintB Geppetto.Token.MINT_LEN
  Geppetto.AccountView.requireMinDataLen lpMint Geppetto.Token.MINT_LEN
  Geppetto.AccountView.requireMinDataLen vaultA Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.AccountView.requireMinDataLen vaultB Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.AccountView.requireMinDataLen userAtaA Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.AccountView.requireMinDataLen userAtaB Geppetto.Token.TOKEN_ACCOUNT_LEN
  Geppetto.AccountView.requireMinDataLen userLpAta Geppetto.Token.TOKEN_ACCOUNT_LEN
  let (lpAmount, off1) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  let (minA, off2) ← Geppetto.Slice.readU64 payloadPtr payloadLen off1
  let (minB, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen off2
  Geppetto.require (lpAmount > 0) ProgramError.invalidInstructionData
  let resA ← Geppetto.Token.accountAmount vaultA
  let resB ← Geppetto.Token.accountAmount vaultB
  let lpSupply ← Geppetto.Token.mintSupply lpMint
  Geppetto.require (lpSupply > 0 && lpAmount <= lpSupply) ProgramError.invalidInstructionData
  let amountA ← mulDiv64 lpAmount resA lpSupply
  let amountB ← mulDiv64 lpAmount resB lpSupply
  Geppetto.require (amountA >= minA && amountB >= minB) (ProgramError.custom 6004)
  Geppetto.Token.burn tokProg userLpAta lpMint user lpAmount
  let bump ← LeanSVM.AccountView.readDataU8 pool OFF_BUMP
  let sbuf ← stackAlloc 96
  let signersArr ← writePoolSigner sbuf (LeanSVM.AccountView.keyPtr mintA) (LeanSVM.AccountView.keyPtr mintB) bump
  let decA ← Geppetto.Token.mintDecimals mintA
  let decB ← Geppetto.Token.mintDecimals mintB
  Geppetto.Token.transferCheckedSigned tokProg vaultA mintA userAtaA pool amountA decA signersArr 1
  Geppetto.Token.transferCheckedSigned tokProg vaultB mintB userAtaB pool amountB decB signersArr 1

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_numAccs, _cursor, ixPtr, ixLen, progId) ← Geppetto.Entrypoint.lazyHeader input
  let (tag, payloadPtr, payloadLen) ← Geppetto.Entrypoint.splitTag1 ixPtr ixLen
  if tag == 0 then
    handleInitialize input payloadPtr payloadLen progId
  else if tag == 1 then
    handleDeposit input payloadPtr payloadLen progId
  else if tag == 2 then
    handleSwap input payloadPtr payloadLen progId
  else if tag == 3 then
    handleWithdraw input payloadPtr payloadLen progId
  else
    Geppetto.fail ProgramError.invalidInstructionData

end GeppettoExamples.Amm

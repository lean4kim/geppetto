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

account_struct Pool (@disc 0x4c4f4f504d4d4101) where
  mint_a  : pubkey
  mint_b  : pubkey
  lp_mint : pubkey
  fee_bps : u64
  bump    : u8

abbrev POOL_DISC   : UInt64 := Pool.DISC
abbrev POOL_SIZE   : UInt64 := Pool.SIZE
abbrev OFF_DISC    : UInt64 := Pool.off_disc
abbrev OFF_MINT_A  : UInt64 := Pool.off_mint_a
abbrev OFF_MINT_B  : UInt64 := Pool.off_mint_b
abbrev OFF_LP_MINT : UInt64 := Pool.off_lp_mint
abbrev OFF_FEE_BPS : UInt64 := Pool.off_fee_bps
abbrev OFF_BUMP    : UInt64 := Pool.off_bump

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
  Geppetto.System.createAccountSigned sysProg payer pool (Geppetto.System.rentExemptMinimum POOL_SIZE) POOL_SIZE progId signersArr 1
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
  let (amountA, off1) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  let (amountB, off2) ← Geppetto.Slice.readU64 payloadPtr payloadLen off1
  let (minLp, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen off2
  Geppetto.require (amountA > 0 && amountB > 0) ProgramError.invalidInstructionData
  let resA ← Geppetto.Token.accountAmount vaultA
  let resB ← Geppetto.Token.accountAmount vaultB
  let lpSupply ← Geppetto.Token.mintSupply lpMint
  let lpToMint : UInt64 ← if lpSupply == 0 then do
    let prod ← Geppetto.Math.checkedMul64 amountA amountB
    pure (Geppetto.Math.isqrt64 prod)
  else do
    Geppetto.require (resA > 0 && resB > 0) ProgramError.invalidAccountData
    let lpA ← Geppetto.Math.mulDiv64 amountA lpSupply resA
    let lpB ← Geppetto.Math.mulDiv64 amountB lpSupply resB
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
  let amountInNet ← Geppetto.Math.mulDiv64 amountIn (10000 - feeBps) 10000
  let bump ← LeanSVM.AccountView.readDataU8 pool OFF_BUMP
  let sbuf ← stackAlloc 96
  let signersArr ← writePoolSigner sbuf (LeanSVM.AccountView.keyPtr mintA) (LeanSVM.AccountView.keyPtr mintB) bump
  let decA ← Geppetto.Token.mintDecimals mintA
  let decB ← Geppetto.Token.mintDecimals mintB
  if aToB != 0 then do
    let denom := resA + amountInNet
    Geppetto.require (denom >= resA) ProgramError.arithmeticOverflow
    let amountOut ← Geppetto.Math.mulDiv64 amountInNet resB denom
    Geppetto.require (amountOut >= minOut && amountOut > 0 && amountOut < resB) (ProgramError.custom 6003)
    Geppetto.Token.transferChecked tokProg userAtaA mintA vaultA user amountIn decA
    Geppetto.Token.transferCheckedSigned tokProg vaultB mintB userAtaB pool amountOut decB signersArr 1
  else do
    let denom := resB + amountInNet
    Geppetto.require (denom >= resB) ProgramError.arithmeticOverflow
    let amountOut ← Geppetto.Math.mulDiv64 amountInNet resA denom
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
  let (lpAmount, off1) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  let (minA, off2) ← Geppetto.Slice.readU64 payloadPtr payloadLen off1
  let (minB, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen off2
  Geppetto.require (lpAmount > 0) ProgramError.invalidInstructionData
  let resA ← Geppetto.Token.accountAmount vaultA
  let resB ← Geppetto.Token.accountAmount vaultB
  let lpSupply ← Geppetto.Token.mintSupply lpMint
  Geppetto.require (lpSupply > 0 && lpAmount <= lpSupply) ProgramError.invalidInstructionData
  let amountA ← Geppetto.Math.mulDiv64 lpAmount resA lpSupply
  let amountB ← Geppetto.Math.mulDiv64 lpAmount resB lpSupply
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

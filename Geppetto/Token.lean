/-
  Geppetto.Token
  Pinocchio-style (`pinocchio-token`) zero-copy SPL Token & Token-2022 state views and CPIs.
-/
import LeanSVM
import Geppetto.Error
import Geppetto.AccountView
import Geppetto.Cpi

namespace Geppetto.Token

open LeanSVM
open LeanSVM.CPI

/-- Verify `tokProg` is the SPL Token program (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`). -/
@[inline] def checkProgram (tokProg : AccountView) : SolanaM Unit :=
  LeanSVM.CPI.checkTokenProg tokProg

/-- Verify `tokProg` is either SPL Token or SPL Token-2022. -/
@[inline] def checkProgramOr2022 (tokProg : AccountView) : SolanaM Unit :=
  LeanSVM.CPI.checkTokenOr2022Prog tokProg

/-! ### Zero-Copy SPL Token Account (165B) & Mint (82B) Field Readers -/

abbrev TOKEN_ACCOUNT_LEN : UInt64 := 165
abbrev MINT_LEN          : UInt64 := 82

/-- Pointer to `mint` pubkey (offset 0) of a zero-copy SPL TokenAccount. -/
@[inline] def accountMintPtr (tokenAcc : AccountView) : Ptr :=
  LeanSVM.AccountView.dataPtr tokenAcc

/-- Pointer to `owner` pubkey (offset 32) of a zero-copy SPL TokenAccount. -/
@[inline] def accountOwnerPtr (tokenAcc : AccountView) : Ptr :=
  LeanSVM.AccountView.dataPtr tokenAcc + 32

/-- Read `amount : UInt64` (offset 64) of a zero-copy SPL TokenAccount. -/
@[inline] def accountAmount (tokenAcc : AccountView) : SolanaM UInt64 :=
  LeanSVM.AccountView.readDataU64 tokenAcc 64

/-- Read `supply : UInt64` (offset 36) of a zero-copy SPL Mint. -/
@[inline] def mintSupply (mintAcc : AccountView) : SolanaM UInt64 :=
  LeanSVM.AccountView.readDataU64 mintAcc 36

/-- Read `decimals : UInt8` (offset 44) of a zero-copy SPL Mint. -/
@[inline] def mintDecimals (mintAcc : AccountView) : SolanaM UInt8 :=
  LeanSVM.AccountView.readDataU8 mintAcc 44

/-- Verify `acc` is owned by the canonical SPL Token program (`Tokenkeg...`). -/
@[noinline] def requireOwnedByTokenProgram (acc : AccountView) : SolanaM Unit := do
  let o := LeanSVM.AccountView.ownerPtr acc
  let w0 ← loadU64 o 0
  let w1 ← loadU64 o 8
  let w2 ← loadU64 o 16
  let w3 ← loadU64 o 24
  Geppetto.require (w0 == TOKEN_PROG_W0 && w1 == TOKEN_PROG_W1 &&
                    w2 == TOKEN_PROG_W2 && w3 == TOKEN_PROG_W3) ProgramError.illegalOwner

/-- Verify `mintAcc` is an initialized canonical SPL Token Mint (82 bytes, `is_initialized == 1`). -/
@[noinline] def requireMintInitialized (mintAcc : AccountView) : SolanaM Unit := do
  requireOwnedByTokenProgram mintAcc
  Geppetto.AccountView.requireDataLen mintAcc MINT_LEN
  let init ← LeanSVM.AccountView.readDataU8 mintAcc 45
  Geppetto.require (init == 1) ProgramError.invalidAccountData

/-- Verify `tokenAcc` is an initialized canonical SPL Token Account (165 bytes, `state == 1`). -/
@[noinline] def requireAccountInitialized (tokenAcc : AccountView) : SolanaM Unit := do
  requireOwnedByTokenProgram tokenAcc
  Geppetto.AccountView.requireDataLen tokenAcc TOKEN_ACCOUNT_LEN
  let state ← LeanSVM.AccountView.readDataU8 tokenAcc 108
  Geppetto.require (state == 1) ProgramError.invalidAccountData

/-- Verify `tokenAcc` is an initialized SPL Token account for `expectedMintPtr` owned by
    `expectedOwnerPtr`, with no delegate and no close authority. -/
@[noinline] def requireVaultClean (tokenAcc : AccountView)
    (expectedMintPtr expectedOwnerPtr : Ptr) : SolanaM Unit := do
  requireAccountInitialized tokenAcc
  let mintOk ← pubkeyEq (accountMintPtr tokenAcc) expectedMintPtr
  Geppetto.require mintOk ProgramError.invalidAccountData
  let ownerOk ← pubkeyEq (accountOwnerPtr tokenAcc) expectedOwnerPtr
  Geppetto.require ownerOk ProgramError.invalidAccountData
  let delOpt ← loadU32 (LeanSVM.AccountView.dataPtr tokenAcc) 72
  Geppetto.require (delOpt == 0) ProgramError.invalidAccountData
  let closeOpt ← loadU32 (LeanSVM.AccountView.dataPtr tokenAcc) 129
  Geppetto.require (closeOpt == 0) ProgramError.invalidAccountData

/-- Verify an LP `mintAcc` has `supply == 0`, `mintAuthority == Some(expectedAuthPtr)`,
    and `freezeAuthority == None`. -/
@[noinline] def requireFreshLpMint (mintAcc : AccountView) (expectedAuthPtr : Ptr) :
    SolanaM Unit := do
  requireMintInitialized mintAcc
  let supply ← mintSupply mintAcc
  Geppetto.require (supply == 0) ProgramError.invalidAccountData
  let authOpt ← loadU32 (LeanSVM.AccountView.dataPtr mintAcc) 0
  Geppetto.require (authOpt == 1) ProgramError.invalidAccountData
  let authOk ← pubkeyEq (LeanSVM.AccountView.dataPtr mintAcc + 4) expectedAuthPtr
  Geppetto.require authOk ProgramError.invalidAccountData
  let freezeOpt ← loadU32 (LeanSVM.AccountView.dataPtr mintAcc) 46
  Geppetto.require (freezeOpt == 0) ProgramError.invalidAccountData

/-! ### SPL Token / Token-2022 CPIs -/

/-- `TokenInstruction::Transfer` (opcode 3) signed by `authority` (or PDA if `signersPtr != 0`). -/
@[noinline] def transferExec (tokProg source dest authority : AccountView)
    (amount : UInt64) (signersPtr signersLen : UInt64) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  -- 40B ix + 48B metas + 168B infos + 9B data = 265 -> 272B
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8  data 0 3
  storeU64 data 1 amount
  writeMeta metas        source    1 0
  writeMeta (metas + 16) dest      1 0
  writeMeta (metas + 32) authority 0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  dest
  writeAccountInfo (infos + 112) authority
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 3 data 9
  Geppetto.Cpi.invokeSigned buf infos 3 signersPtr signersLen

/-- `TokenInstruction::Transfer` (opcode 3) signed by transaction signer `authority`. -/
@[inline] def transfer (tokProg source dest authority : AccountView) (amount : UInt64) :
    SolanaM Unit :=
  transferExec tokProg source dest authority amount 0 0

/-- `TokenInstruction::TransferChecked` (opcode 12) signed by transaction signer `authority`. -/
@[inline] def transferChecked (tokProg source mint dest authority : AccountView)
    (amount : UInt64) (decimals : UInt8) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  LeanSVM.CPI.tokenTransferChecked tokProg source mint dest authority amount decimals

/-- `TokenInstruction::TransferChecked` (opcode 12) signed by a PDA (`signersPtr`, `signersLen`). -/
@[noinline] def transferCheckedSigned (tokProg source mint dest pdaAuthority : AccountView)
    (amount : UInt64) (decimals : UInt8) (signersPtr signersLen : UInt64) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 12
  storeU64 data 1 amount
  storeU8  data 9 decimals
  writeMeta metas        source       1 0
  writeMeta (metas + 16) mint         0 0
  writeMeta (metas + 32) dest         1 0
  writeMeta (metas + 48) pdaAuthority 0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) pdaAuthority
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 4 data 10
  Geppetto.Cpi.invokeSigned buf infos 4 signersPtr signersLen

/-- `TokenInstruction::CloseAccount` (opcode 9) signed by `authority` (or PDA if `signersPtr != 0`). -/
@[noinline] def closeAccountExec (tokProg account dest authority : AccountView)
    (signersPtr signersLen : UInt64) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  -- 40B ix + 48B metas + 168B infos + 1B data = 257 -> 264B
  let buf ← stackAlloc 264
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8 data 0 9
  writeMeta metas        account   1 0
  writeMeta (metas + 16) dest      1 0
  writeMeta (metas + 32) authority 0 1
  writeAccountInfo infos         account
  writeAccountInfo (infos + 56)  dest
  writeAccountInfo (infos + 112) authority
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 3 data 1
  Geppetto.Cpi.invokeSigned buf infos 3 signersPtr signersLen

/-- `TokenInstruction::InitializeAccount3` (opcode 18). -/
@[inline] def initializeAccount3 (tokProg account mint : AccountView) (ownerKeyPtr : Ptr) :
    SolanaM Unit := do
  checkProgramOr2022 tokProg
  LeanSVM.CPI.tokenInitializeAccount3 tokProg account mint ownerKeyPtr

/-- `TokenInstruction::MintTo` (opcode 7) signed by `mintAuthority` (or PDA if `signersPtr != 0`). -/
@[noinline] def mintToExec (tokProg mint dest mintAuthority : AccountView)
    (amount : UInt64) (signersPtr signersLen : UInt64) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8  data 0 7
  storeU64 data 1 amount
  writeMeta metas        mint          1 0
  writeMeta (metas + 16) dest          1 0
  writeMeta (metas + 32) mintAuthority 0 1
  writeAccountInfo infos         mint
  writeAccountInfo (infos + 56)  dest
  writeAccountInfo (infos + 112) mintAuthority
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 3 data 9
  Geppetto.Cpi.invokeSigned buf infos 3 signersPtr signersLen

@[inline] def mintTo (tokProg mint dest mintAuthority : AccountView) (amount : UInt64) :
    SolanaM Unit :=
  mintToExec tokProg mint dest mintAuthority amount 0 0

/-- `TokenInstruction::Burn` (opcode 8) signed by `authority`. -/
@[inline] def burn (tokProg account mint authority : AccountView) (amount : UInt64) :
    SolanaM Unit := do
  checkProgramOr2022 tokProg
  LeanSVM.CPI.tokenBurn tokProg account mint authority amount

/-- `TokenInstruction::Approve` (opcode 4) signed by `owner`. -/
@[noinline] def approve (tokProg source delegate owner : AccountView) (amount : UInt64) :
    SolanaM Unit := do
  checkProgramOr2022 tokProg
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8  data 0 4
  storeU64 data 1 amount
  writeMeta metas        source   1 0
  writeMeta (metas + 16) delegate 0 0
  writeMeta (metas + 32) owner    0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  delegate
  writeAccountInfo (infos + 112) owner
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 3 data 9
  Geppetto.Cpi.invoke buf infos 3

/-- `TokenInstruction::Revoke` (opcode 5) signed by `owner`. -/
@[noinline] def revoke (tokProg source owner : AccountView) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  let buf ← stackAlloc 200
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU8 data 0 5
  writeMeta metas        source 1 0
  writeMeta (metas + 16) owner  0 1
  writeAccountInfo infos        source
  writeAccountInfo (infos + 56) owner
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 2 data 1
  Geppetto.Cpi.invoke buf infos 2

@[inline] private def copyPubkey (dst offset src : Ptr) : SolanaM Unit := do
  storeU64 dst offset        (← rawLoadU64 src)
  storeU64 dst (offset + 8)  (← rawLoadU64 (src + 8))
  storeU64 dst (offset + 16) (← rawLoadU64 (src + 16))
  storeU64 dst (offset + 24) (← rawLoadU64 (src + 24))

/-- `TokenInstruction::InitializeMint2` (opcode 20).
    Pass `freezeAuthPtr := 0` for no freeze authority. -/
@[noinline] def initializeMint2 (tokProg mint : AccountView) (decimals : UInt8)
    (mintAuthPtr : Ptr) (freezeAuthPtr : Ptr := 0) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  -- 40B ix + 16B meta + 56B info + 67B max data = 179 -> 184B
  let buf ← stackAlloc 184
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  storeU8 data 0 20
  storeU8 data 1 decimals
  copyPubkey data 2 mintAuthPtr
  let dataLen : UInt64 ←
    if freezeAuthPtr == 0 then do
      storeU8 data 34 0
      pure 35
    else do
      storeU8 data 34 1
      copyPubkey data 35 freezeAuthPtr
      pure 67
  writeMeta metas mint 1 0
  writeAccountInfo infos mint
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 1 data dataLen
  Geppetto.Cpi.invoke buf infos 1

/-- `TokenInstruction::SetAuthority` (opcode 6).
    `authorityType`: 0=MintTokens, 1=FreezeAccount, 2=AccountOwner, 3=CloseAccount.
    Pass `newAuthPtr := 0` to clear the authority. -/
@[noinline] def setAuthority (tokProg account currentAuth : AccountView)
    (authorityType : UInt8) (newAuthPtr : Ptr := 0)
    (signersPtr signersLen : UInt64 := 0) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  -- 40B ix + 32B metas + 112B infos + 35B max data = 219 -> 224B
  let buf ← stackAlloc 224
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU8 data 0 6
  storeU8 data 1 authorityType
  let dataLen : UInt64 ←
    if newAuthPtr == 0 then do
      storeU8 data 2 0
      pure 3
    else do
      storeU8 data 2 1
      copyPubkey data 3 newAuthPtr
      pure 35
  writeMeta metas        account     1 0
  writeMeta (metas + 16) currentAuth 0 1
  writeAccountInfo infos        account
  writeAccountInfo (infos + 56) currentAuth
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 2 data dataLen
  Geppetto.Cpi.invokeSigned buf infos 2 signersPtr signersLen

/-- `TokenInstruction::FreezeAccount` (opcode 10). -/
@[noinline] def freezeAccount (tokProg account mint authority : AccountView)
    (signersPtr signersLen : UInt64 := 0) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  let buf ← stackAlloc 264
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8 data 0 10
  writeMeta metas        account   1 0
  writeMeta (metas + 16) mint      0 0
  writeMeta (metas + 32) authority 0 1
  writeAccountInfo infos         account
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) authority
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 3 data 1
  Geppetto.Cpi.invokeSigned buf infos 3 signersPtr signersLen

/-- `TokenInstruction::ThawAccount` (opcode 11). -/
@[noinline] def thawAccount (tokProg account mint authority : AccountView)
    (signersPtr signersLen : UInt64 := 0) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  let buf ← stackAlloc 264
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8 data 0 11
  writeMeta metas        account   1 0
  writeMeta (metas + 16) mint      0 0
  writeMeta (metas + 32) authority 0 1
  writeAccountInfo infos         account
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) authority
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 3 data 1
  Geppetto.Cpi.invokeSigned buf infos 3 signersPtr signersLen

/-- `TokenInstruction::SyncNative` (opcode 17). -/
@[noinline] def syncNative (tokProg account : AccountView) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  -- 40B ix + 16B meta + 56B info + 1B data = 113 -> 120B
  let buf ← stackAlloc 120
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  storeU8 data 0 17
  writeMeta metas account 1 0
  writeAccountInfo infos account
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 1 data 1
  Geppetto.Cpi.invoke buf infos 1

/-- `TokenInstruction::MintToChecked` (opcode 14). -/
@[noinline] def mintToChecked (tokProg mint dest mintAuthority : AccountView)
    (amount : UInt64) (decimals : UInt8)
    (signersPtr signersLen : UInt64 := 0) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  -- 40B ix + 48B metas + 168B infos + 10B data = 266 -> 272B
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8  data 0 14
  storeU64 data 1 amount
  storeU8  data 9 decimals
  writeMeta metas        mint          1 0
  writeMeta (metas + 16) dest          1 0
  writeMeta (metas + 32) mintAuthority 0 1
  writeAccountInfo infos         mint
  writeAccountInfo (infos + 56)  dest
  writeAccountInfo (infos + 112) mintAuthority
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 3 data 10
  Geppetto.Cpi.invokeSigned buf infos 3 signersPtr signersLen

/-- `TokenInstruction::BurnChecked` (opcode 15). -/
@[noinline] def burnChecked (tokProg account mint authority : AccountView)
    (amount : UInt64) (decimals : UInt8)
    (signersPtr signersLen : UInt64 := 0) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  -- 40B ix + 48B metas + 168B infos + 10B data = 266 -> 272B
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8  data 0 15
  storeU64 data 1 amount
  storeU8  data 9 decimals
  writeMeta metas        account   1 0
  writeMeta (metas + 16) mint      1 0
  writeMeta (metas + 32) authority 0 1
  writeAccountInfo infos         account
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) authority
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 3 data 10
  Geppetto.Cpi.invokeSigned buf infos 3 signersPtr signersLen

/-- Token-2022 TLV extension header offset (`165` base length + `1` byte `AccountType`). -/
def TLV_START : UInt64 := 166

/-- Return `true` if a Token/Token-2022 account or mint has TLV extension bytes beyond `baseLen`. -/
@[inline] def hasExtensions (acc : AccountView) (baseLen : UInt64) : SolanaM Bool := do
  let dlen ← LeanSVM.AccountView.dataLen acc
  pure (dlen > baseLen)

/-- Fail with `InvalidAccountData` if `acc` has any Token-2022 TLV extensions beyond `baseLen`. -/
@[inline] def requireNoExtensions (acc : AccountView) (baseLen : UInt64) : SolanaM Unit := do
  let dlen ← LeanSVM.AccountView.dataLen acc
  if dlen != baseLen then Geppetto.fail ProgramError.invalidAccountData

private def findTlvLoop (dptr : Ptr) (dlen pos : UInt64) (targetType : UInt16)
    (fuel : Nat) : SolanaM (Option (Ptr × UInt16)) := do
  match fuel with
  | 0 => pure none
  | fuel' + 1 =>
    if pos + 4 > dlen then pure none
    else
      let extType ← rawLoadU16 (dptr + pos)
      if extType == 0 then pure none
      else
        let extLen ← rawLoadU16 (dptr + pos + 2)
        let valEnd := pos + 4 + extLen.toUInt64
        if valEnd > dlen then Geppetto.fail ProgramError.invalidAccountData
        if extType == targetType then pure (some (dptr + pos + 4, extLen))
        else findTlvLoop dptr dlen valEnd targetType fuel'

/-- Scan Token-2022 TLV extensions on `acc` for `extType`, returning `(valuePtr, valueLen)` if present. -/
@[inline] def findTlvExtension (acc : AccountView) (extType : UInt16) :
    SolanaM (Option (Ptr × UInt16)) := do
  let dlen ← LeanSVM.AccountView.dataLen acc
  if dlen <= TLV_START then pure none
  else
    let dptr := LeanSVM.AccountView.dataPtr acc
    findTlvLoop dptr dlen TLV_START extType 32

/-- Token-2022 `TransferFeeInstruction::TransferCheckedWithFee` (opcode 26, sub-opcode 1). -/
@[noinline] def transferCheckedWithFee (tokProg source mint dest authority : AccountView)
    (amount : UInt64) (decimals : UInt8) (fee : UInt64)
    (signersPtr signersLen : UInt64 := 0) : SolanaM Unit := do
  checkProgramOr2022 tokProg
  -- 40B ix + 64B metas + 224B infos + 19B data = 347 -> 352B
  let buf ← stackAlloc 352
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 26
  storeU8  data 1 1
  storeU64 data 2 amount
  storeU8  data 10 decimals
  storeU64 data 11 fee
  writeMeta metas        source    1 0
  writeMeta (metas + 16) mint      0 0
  writeMeta (metas + 32) dest      1 0
  writeMeta (metas + 48) authority 0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) authority
  writeInstruction buf (LeanSVM.AccountView.keyPtr tokProg) metas 4 data 19
  Geppetto.Cpi.invokeSigned buf infos 4 signersPtr signersLen

end Geppetto.Token

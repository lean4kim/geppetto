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

end Geppetto.Token

/-
  GeppettoExamples.Escrow
  Pinocchio-style SPL Token Escrow (Make / Take / Refund) in Geppetto.

  Escrow PDA state (113 bytes):
    [0..8)     seed    : UInt64
    [8..40)    maker   : Pubkey
    [40..72)   mintA   : Pubkey
    [72..104)  mintB   : Pubkey
    [104..112) receive : UInt64
    [112]      bump    : UInt8

  PDA seeds: `["escrow", maker (32B), seed (8B LE), bump (1B)]`

  Instructions:
    tag 0 (Make):   payload [seed: u64, receive: u64, deposit: u64, bump: u8] (25B)
      accounts: [maker(W,S), escrow(W), mintA, mintB, makerAtaA(W), vault(W), sysProg, tokProg]
    tag 1 (Take):   payload []
      accounts: [taker(W,S), maker(W), escrow(W), mintA, mintB, vault(W), takerAtaA(W), takerAtaB(W), makerAtaB(W), tokProg]
    tag 2 (Refund): payload []
      accounts: [maker(W,S), escrow(W), mintA, vault(W), makerAtaA(W), tokProg]
-/
import Geppetto

namespace GeppettoExamples.Escrow

open LeanSVM
open LeanSVM.CPI
open Geppetto

account_struct EscrowState where
  seed           : u64
  maker          : pubkey
  mint_a         : pubkey
  mint_b         : pubkey
  vault          : pubkey
  deposit_amount : u64
  receive        : u64
  bump           : u8

abbrev ESCROW_SIZE    : UInt64 := EscrowState.SIZE
abbrev OFF_SEED       : UInt64 := EscrowState.off_seed
abbrev OFF_MAKER      : UInt64 := EscrowState.off_maker
abbrev OFF_MINT_A     : UInt64 := EscrowState.off_mint_a
abbrev OFF_MINT_B     : UInt64 := EscrowState.off_mint_b
abbrev OFF_VAULT      : UInt64 := EscrowState.off_vault
abbrev OFF_DEPOSIT    : UInt64 := EscrowState.off_deposit_amount
abbrev OFF_RECEIVE    : UInt64 := EscrowState.off_receive
abbrev OFF_BUMP       : UInt64 := EscrowState.off_bump

abbrev IX_MAKE   : UInt8 := 0
abbrev IX_TAKE   : UInt8 := 1
abbrev IX_REFUND : UInt8 := 2

/-- `"escrow"` (6 bytes LE: `"escr"` + `"ow"`). -/
@[inline] def writeEscrowTag (ptr : Ptr) : SolanaM Unit := do
  rawStoreU32 ptr       0x72637365 -- "escr"
  rawStoreU16 (ptr + 4) 0x776f     -- "ow"

/-- Verify Escrow PDA: `["escrow", makerKeyPtr, seed_le8, bump]`. -/
@[noinline] def verifyEscrowPda
    (escrowKeyPtr makerKeyPtr progIdPtr : Ptr) (seed : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← rawStackAlloc 192
  -- [0..6]: "escrow", [8..16]: seed, [16]: bump, [17..38]: marker, [48..80]: out, [80..192]: 7 slices
  writeEscrowTag buf
  rawStoreU64 (buf + 8) seed
  rawStoreU8 (buf + 16) bump
  Geppetto.Pda.writePdaMarker (buf + 17)
  let outPtr := buf + 48
  let slices := buf + 80
  Geppetto.Pda.writeShaSlice slices 0 buf 6
  Geppetto.Pda.writeShaSlice slices 1 makerKeyPtr 32
  Geppetto.Pda.writeShaSlice slices 2 (buf + 8) 8
  Geppetto.Pda.writeShaSlice slices 3 (buf + 16) 1
  Geppetto.Pda.writeShaSlice slices 4 progIdPtr 32
  Geppetto.Pda.writeShaSlice slices 5 (buf + 17) 21
  let rc ← sha256 slices 6 outPtr
  SolanaM.require (rc == 0) ProgramError.invalidSeeds
  let eq ← pubkeyEq escrowKeyPtr outPtr
  SolanaM.require eq ProgramError.invalidSeeds

/-- Build 4-seed `SolSignerSeedsC` `["escrow", makerKeyPtr, seed_le8, [bump]]` in `sbuf` (96B). -/
@[noinline] def writeEscrowSigner
    (sbuf makerKeyPtr : Ptr) (seed : UInt64) (bump : UInt8) : SolanaM Ptr := do
  -- sbuf[0..6]: "escrow", sbuf[8..16]: seed, sbuf[16]: bump, sbuf[24..88]: 4*16 seedsArr, sbuf[88..104]: signersArr
  writeEscrowTag sbuf
  rawStoreU64 (sbuf + 8) seed
  rawStoreU8 (sbuf + 16) bump
  let seedsArr   := sbuf + 24
  let signersArr := sbuf + 88
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  6
  storeU64 seedsArr 16 makerKeyPtr
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 8)
  storeU64 seedsArr 40 8
  storeU64 seedsArr 48 (sbuf + 16)
  storeU64 seedsArr 56 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 4
  return signersArr

@[noinline] def handleMake (input : Ptr) (payloadPtr payloadLen : UInt64) (progId : Ptr) :
    SolanaM Unit := do
  let (maker, escrow, mintA, mintB, makerAtaA, vault, sysProg, tokProg, _ix, _) ←
    Input.parseStrict8 input ProgramError.invalidAccountData
  let makerM     ← Geppetto.Safe.checkMutSigner maker
  let escrowE    ← Geppetto.Safe.checkEmpty escrow
  let makerAtaAW ← Geppetto.Safe.checkWritable makerAtaA
  let vaultW     ← Geppetto.Safe.checkWritable vault
  let sysProgV   ← Geppetto.Safe.checkSystemProg sysProg
  let tokProgV   ← Geppetto.Safe.checkTokenProg tokProg
  Geppetto.Token.requireMintInitialized mintA
  Geppetto.Token.requireMintInitialized mintB
  Geppetto.Token.requireVaultClean vaultW.raw (LeanSVM.AccountView.keyPtr mintA) (LeanSVM.AccountView.keyPtr escrowE.raw)
  let (seed, off1) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  let (receive, off2) ← Geppetto.Slice.readU64 payloadPtr payloadLen off1
  let (deposit, off3) ← Geppetto.Slice.readU64 payloadPtr payloadLen off2
  let (bump, _) ← Geppetto.Slice.readU8 payloadPtr payloadLen off3
  Geppetto.require (receive > 0 && deposit > 0) ProgramError.invalidInstructionData
  verifyEscrowPda (LeanSVM.AccountView.keyPtr escrowE.raw) (LeanSVM.AccountView.keyPtr makerM.raw) progId seed bump
  let sbuf ← stackAlloc 104
  let signersArr ← writeEscrowSigner sbuf (LeanSVM.AccountView.keyPtr makerM.raw) seed bump
  Geppetto.System.createPdaAccount sysProgV.raw makerM.raw escrowE.raw progId ESCROW_SIZE signersArr 1
  -- Write Escrow state
  LeanSVM.AccountView.writeDataU64 escrowE.raw OFF_SEED seed
  pubkeyCopy (LeanSVM.AccountView.dataPtr escrowE.raw + OFF_MAKER)  (LeanSVM.AccountView.keyPtr makerM.raw)
  pubkeyCopy (LeanSVM.AccountView.dataPtr escrowE.raw + OFF_MINT_A) (LeanSVM.AccountView.keyPtr mintA)
  pubkeyCopy (LeanSVM.AccountView.dataPtr escrowE.raw + OFF_MINT_B) (LeanSVM.AccountView.keyPtr mintB)
  pubkeyCopy (LeanSVM.AccountView.dataPtr escrowE.raw + OFF_VAULT)  (LeanSVM.AccountView.keyPtr vaultW.raw)
  LeanSVM.AccountView.writeDataU64 escrowE.raw OFF_DEPOSIT deposit
  LeanSVM.AccountView.writeDataU64 escrowE.raw OFF_RECEIVE receive
  LeanSVM.AccountView.writeDataU8 escrowE.raw OFF_BUMP bump
  -- Transfer `deposit` of mintA from makerAtaA -> vault
  let decA ← Geppetto.Token.mintDecimals mintA
  Geppetto.Safe.tokenTransferChecked tokProgV makerAtaAW mintA vaultW makerM.asSigner deposit decA

@[noinline] def handleTake (input : Ptr) (payloadPtr payloadLen : UInt64) (progId : Ptr) :
    SolanaM Unit := do
  -- Accounts: [taker(0), maker(1), escrow(2), mintA(3), mintB(4), vault(5), takerAtaA(6), takerAtaB(7), makerAtaB(8), tokProg(9)]
  let n ← Input.numAccounts input
  Geppetto.require (n >= 10) ProgramError.notEnoughAccountKeys
  let taker := Input.firstAccount input
  let maker ← LeanSVM.AccountView.nextCursor taker
  let escrow ← LeanSVM.AccountView.nextCursor maker
  let mintA ← LeanSVM.AccountView.nextCursor escrow
  let mintB ← LeanSVM.AccountView.nextCursor mintA
  let vault ← LeanSVM.AccountView.nextCursor mintB
  let takerAtaA ← LeanSVM.AccountView.nextCursor vault
  let takerAtaB ← LeanSVM.AccountView.nextCursor takerAtaA
  let makerAtaB ← LeanSVM.AccountView.nextCursor takerAtaB
  let tokProg ← LeanSVM.AccountView.nextCursor makerAtaB
  Geppetto.AccountView.requireNonDup taker
  Geppetto.AccountView.requireNonDup maker
  Geppetto.AccountView.requireNonDup escrow
  Geppetto.AccountView.requireNonDup mintA
  Geppetto.AccountView.requireNonDup mintB
  Geppetto.AccountView.requireNonDup vault
  Geppetto.AccountView.requireNonDup takerAtaA
  Geppetto.AccountView.requireNonDup takerAtaB
  Geppetto.AccountView.requireNonDup makerAtaB
  Geppetto.AccountView.requireNonDup tokProg
  let takerS     ← Geppetto.Safe.checkSigner taker
  let makerW     ← Geppetto.Safe.checkWritable maker
  let escrowW    ← Geppetto.Safe.checkWritable escrow
  let escrowV    ← Geppetto.Safe.checkOwned escrow progId ESCROW_SIZE
  let vaultW     ← Geppetto.Safe.checkWritable vault
  let takerAtaAW ← Geppetto.Safe.checkWritable takerAtaA
  let takerAtaBW ← Geppetto.Safe.checkWritable takerAtaB
  let makerAtaBW ← Geppetto.Safe.checkWritable makerAtaB
  let tokProgV   ← Geppetto.Safe.checkTokenProg tokProg
  Geppetto.Token.requireMintInitialized mintA
  Geppetto.Token.requireMintInitialized mintB
  Geppetto.Token.requireAccountInitialized vaultW.raw
  Geppetto.Token.requireAccountInitialized makerAtaBW.raw
  let (maxPayment, off1) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  let (minReceipt, _)    ← Geppetto.Slice.readU64 payloadPtr payloadLen off1
  -- Validate escrow fields match accounts
  let makerOk ← pubkeyEq (LeanSVM.AccountView.dataPtr escrowV.raw + OFF_MAKER) (LeanSVM.AccountView.keyPtr makerW.raw)
  Geppetto.require makerOk ProgramError.invalidAccountData
  let mintAOk ← pubkeyEq (LeanSVM.AccountView.dataPtr escrowV.raw + OFF_MINT_A) (LeanSVM.AccountView.keyPtr mintA)
  Geppetto.require mintAOk ProgramError.invalidAccountData
  let mintBOk ← pubkeyEq (LeanSVM.AccountView.dataPtr escrowV.raw + OFF_MINT_B) (LeanSVM.AccountView.keyPtr mintB)
  Geppetto.require mintBOk ProgramError.invalidAccountData
  let vaultOk ← pubkeyEq (LeanSVM.AccountView.dataPtr escrowV.raw + OFF_VAULT) (LeanSVM.AccountView.keyPtr vaultW.raw)
  Geppetto.require vaultOk ProgramError.invalidAccountData
  let payMintOk ← pubkeyEq (Geppetto.Token.accountMintPtr makerAtaBW.raw) (LeanSVM.AccountView.keyPtr mintB)
  Geppetto.require payMintOk ProgramError.invalidAccountData
  let payOwnerOk ← pubkeyEq (Geppetto.Token.accountOwnerPtr makerAtaBW.raw) (LeanSVM.AccountView.keyPtr makerW.raw)
  Geppetto.require payOwnerOk ProgramError.invalidAccountData
  let seed ← LeanSVM.AccountView.readDataU64 escrowV.raw OFF_SEED
  let depositAmt ← LeanSVM.AccountView.readDataU64 escrowV.raw OFF_DEPOSIT
  let receive ← LeanSVM.AccountView.readDataU64 escrowV.raw OFF_RECEIVE
  let bump ← LeanSVM.AccountView.readDataU8 escrowV.raw OFF_BUMP
  Geppetto.require (receive <= maxPayment) ProgramError.invalidInstructionData
  verifyEscrowPda (LeanSVM.AccountView.keyPtr escrowV.raw) (LeanSVM.AccountView.keyPtr makerW.raw) progId seed bump
  let vaultAmt ← Geppetto.Token.accountAmount vaultW.raw
  Geppetto.require (vaultAmt >= depositAmt && vaultAmt >= minReceipt && vaultAmt > 0) ProgramError.invalidAccountData
  -- 1. Taker sends `receive` of mintB to makerAtaB
  let decB ← Geppetto.Token.mintDecimals mintB
  Geppetto.Safe.tokenTransferChecked tokProgV takerAtaBW mintB makerAtaBW takerS receive decB
  let vaultAmt ← Geppetto.Token.accountAmount vaultW.raw
  let decA ← Geppetto.Token.mintDecimals mintA
  let sbuf ← stackAlloc 104
  let signersArr ← writeEscrowSigner sbuf (LeanSVM.AccountView.keyPtr makerW.raw) seed bump
  Geppetto.Safe.tokenTransferCheckedSigned tokProgV vaultW mintA takerAtaAW escrowV vaultAmt decA signersArr 1
  -- 3. Close vault token account -> maker
  Geppetto.Safe.tokenCloseAccount tokProgV vaultW makerW escrowV.raw signersArr 1
  -- 4. Close escrow PDA -> maker
  Geppetto.AccountView.close escrowW.raw makerW.raw

@[noinline] def handleRefund (input : Ptr) (progId : Ptr) : SolanaM Unit := do
  -- Accounts: [maker(0), escrow(1), mintA(2), vault(3), makerAtaA(4), tokProg(5)]
  let (maker, escrow, mintA, vault, makerAtaA, tokProg, _ix, _) ←
    Input.parseStrict6 input ProgramError.invalidAccountData
  let makerM     ← Geppetto.Safe.checkMutSigner maker
  let escrowW    ← Geppetto.Safe.checkWritable escrow
  let escrowV    ← Geppetto.Safe.checkOwned escrow progId ESCROW_SIZE
  let vaultW     ← Geppetto.Safe.checkWritable vault
  let makerAtaAW ← Geppetto.Safe.checkWritable makerAtaA
  let tokProgV   ← Geppetto.Safe.checkTokenProg tokProg
  Geppetto.Token.requireMintInitialized mintA
  Geppetto.Token.requireAccountInitialized vaultW.raw
  let makerOk ← pubkeyEq (LeanSVM.AccountView.dataPtr escrowV.raw + OFF_MAKER) (LeanSVM.AccountView.keyPtr makerM.raw)
  Geppetto.require makerOk ProgramError.missingRequiredSignature
  let mintAOk ← pubkeyEq (LeanSVM.AccountView.dataPtr escrowV.raw + OFF_MINT_A) (LeanSVM.AccountView.keyPtr mintA)
  Geppetto.require mintAOk ProgramError.invalidAccountData
  let vaultOk ← pubkeyEq (LeanSVM.AccountView.dataPtr escrowV.raw + OFF_VAULT) (LeanSVM.AccountView.keyPtr vaultW.raw)
  Geppetto.require vaultOk ProgramError.invalidAccountData
  let seed ← LeanSVM.AccountView.readDataU64 escrowV.raw OFF_SEED
  let bump ← LeanSVM.AccountView.readDataU8 escrowV.raw OFF_BUMP
  verifyEscrowPda (LeanSVM.AccountView.keyPtr escrowV.raw) (LeanSVM.AccountView.keyPtr makerM.raw) progId seed bump
  let vaultAmt ← Geppetto.Token.accountAmount vaultW.raw
  let decA ← Geppetto.Token.mintDecimals mintA
  let sbuf ← stackAlloc 104
  let signersArr ← writeEscrowSigner sbuf (LeanSVM.AccountView.keyPtr makerM.raw) seed bump
  if vaultAmt > 0 then
    Geppetto.Safe.tokenTransferCheckedSigned tokProgV vaultW mintA makerAtaAW escrowV vaultAmt decA signersArr 1
  Geppetto.Safe.tokenCloseAccount tokProgV vaultW makerM.asWritable escrowV.raw signersArr 1
  Geppetto.AccountView.close escrowW.raw makerM.raw

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_numAccs, _cursor, ixPtr, ixLen, progId) ← Geppetto.Entrypoint.lazyHeader input
  let (tag, payloadPtr, payloadLen) ← Geppetto.Entrypoint.splitTag1 ixPtr ixLen
  if tag == IX_MAKE then
    handleMake input payloadPtr payloadLen progId
  else if tag == IX_TAKE then
    handleTake input payloadPtr payloadLen progId
  else if tag == IX_REFUND then
    handleRefund input progId
  else
    Geppetto.fail ProgramError.invalidInstructionData

end GeppettoExamples.Escrow

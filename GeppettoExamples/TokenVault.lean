/-
  GeppettoExamples.TokenVault
  Time-locked PDA Token Vault using `Geppetto.Sysvar.Clock`, `Geppetto.Pda`, and `Geppetto.Token`.
  Vault state PDA (49 bytes):
    [0..32)  owner     : Pubkey
    [32..40) unlockTs  : UInt64
    [40]     bump      : UInt8
  Seeds: `["vault", owner, bump]`
  Instructions:
    tag 0 (InitLock): payload [unlockTs: u64, bump: u8] — [owner(W,S), vaultState(W), sysProg]
    tag 1 (Withdraw): payload [amount: u64] — [owner(S), vaultState, vaultAta(W), destAta(W), mint, tokProg]
-/
import Geppetto

namespace GeppettoExamples.TokenVault

open LeanSVM
open Geppetto

account_struct VaultState where
  owner     : pubkey
  unlock_ts : u64
  bump      : u8

abbrev VAULT_STATE_SIZE : UInt64 := VaultState.SIZE
abbrev OFF_OWNER        : UInt64 := VaultState.off_owner
abbrev OFF_UNLOCK_TS    : UInt64 := VaultState.off_unlock_ts
abbrev OFF_BUMP         : UInt64 := VaultState.off_bump

@[inline] def writeVaultTag (ptr : Ptr) : SolanaM Unit := do
  rawStoreU32 ptr       0x6c756176 -- "vaul"
  rawStoreU8  (ptr + 4) 0x74       -- "t"

@[noinline] def verifyVaultPda (vaultKeyPtr ownerKeyPtr progIdPtr : Ptr) (bump : UInt8) :
    SolanaM Unit := do
  let sbuf ← stackAlloc 8
  writeVaultTag sbuf
  Geppetto.Pda.requirePda2 vaultKeyPtr progIdPtr sbuf 5 ownerKeyPtr 32 bump

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_numAccs, _cursor, ixPtr, ixLen, progId) ← Geppetto.Entrypoint.lazyHeader input
  let (tag, payloadPtr, payloadLen) ← Geppetto.Entrypoint.splitTag1 ixPtr ixLen
  if tag == 0 then
    let (owner, vaultState, sysProg, _ix, _) ←
      Input.parseStrict3 input ProgramError.invalidAccountData
    let ownerV      ← Geppetto.Safe.checkMutSigner owner
    let vaultStateE ← Geppetto.Safe.checkEmpty vaultState
    let sysProgV    ← Geppetto.Safe.checkSystemProg sysProg
    let (unlockTs, off1) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
    Geppetto.require ((unlockTs >>> 63) == 0) ProgramError.invalidInstructionData
    let (bump, _) ← Geppetto.Slice.readU8 payloadPtr payloadLen off1
    verifyVaultPda (LeanSVM.AccountView.keyPtr vaultStateE.raw) (LeanSVM.AccountView.keyPtr ownerV.raw) progId bump
    let sbuf ← stackAlloc 80
    writeVaultTag sbuf
    let signersArr ← Geppetto.Cpi.writeSignerSeeds3 (sbuf + 8) sbuf 5 (LeanSVM.AccountView.keyPtr ownerV.raw) 32 bump
    Geppetto.System.createPdaAccount sysProgV.raw ownerV.raw vaultStateE.raw progId VAULT_STATE_SIZE signersArr 1
    pubkeyCopy (LeanSVM.AccountView.dataPtr vaultStateE.raw + OFF_OWNER) (LeanSVM.AccountView.keyPtr ownerV.raw)
    LeanSVM.AccountView.writeDataU64 vaultStateE.raw OFF_UNLOCK_TS unlockTs
    LeanSVM.AccountView.writeDataU8 vaultStateE.raw OFF_BUMP bump
  else if tag == 1 then
    let (owner, vaultState, vaultAta, destAta, mint, tokProg, _ix, _) ←
      Input.parseStrict6 input ProgramError.invalidAccountData
    let ownerS      ← Geppetto.Safe.checkSigner owner
    let vaultStateV ← Geppetto.Safe.checkOwned vaultState progId VAULT_STATE_SIZE
    let vaultAtaW   ← Geppetto.Safe.checkWritable vaultAta
    let destAtaW    ← Geppetto.Safe.checkWritable destAta
    let tokProgV    ← Geppetto.Safe.checkTokenProg tokProg
    Geppetto.Token.requireMintInitialized mint
    let ownerOk ← pubkeyEq (LeanSVM.AccountView.dataPtr vaultStateV.raw + OFF_OWNER) (LeanSVM.AccountView.keyPtr ownerS.raw)
    Geppetto.require ownerOk ProgramError.missingRequiredSignature
    let unlockTs ← LeanSVM.AccountView.readDataU64 vaultStateV.raw OFF_UNLOCK_TS
    let nowTs ← Geppetto.Sysvar.Clock.unixTimestamp
    Geppetto.require ((nowTs >>> 63) == 0 && (unlockTs >>> 63) == 0 && nowTs >= unlockTs) (ProgramError.custom 6001)
    let bump ← LeanSVM.AccountView.readDataU8 vaultStateV.raw OFF_BUMP
    verifyVaultPda (LeanSVM.AccountView.keyPtr vaultStateV.raw) (LeanSVM.AccountView.keyPtr ownerS.raw) progId bump
    let (amount, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
    let dec ← Geppetto.Token.mintDecimals mint
    let sbuf ← stackAlloc 80
    writeVaultTag sbuf
    let signersArr ← Geppetto.Cpi.writeSignerSeeds3 (sbuf + 8) sbuf 5 (LeanSVM.AccountView.keyPtr ownerS.raw) 32 bump
    Geppetto.Safe.tokenTransferCheckedSigned tokProgV vaultAtaW mint destAtaW vaultStateV amount dec signersArr 1
  else
    Geppetto.fail ProgramError.invalidInstructionData

end GeppettoExamples.TokenVault

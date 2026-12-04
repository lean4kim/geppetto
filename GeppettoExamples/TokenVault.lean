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

abbrev VAULT_STATE_SIZE : UInt64 := 41
abbrev OFF_OWNER     : UInt64 := 0
abbrev OFF_UNLOCK_TS : UInt64 := 32
abbrev OFF_BUMP      : UInt64 := 40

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
    Geppetto.AccountView.requireSigner owner
    Geppetto.AccountView.requireWritable owner
    Geppetto.AccountView.requireWritable vaultState
    Geppetto.AccountView.requireEmpty vaultState
    Geppetto.System.checkProgram sysProg
    let (unlockTs, off1) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
    let (bump, _) ← Geppetto.Slice.readU8 payloadPtr payloadLen off1
    verifyVaultPda (LeanSVM.AccountView.keyPtr vaultState) (LeanSVM.AccountView.keyPtr owner) progId bump
    let sbuf ← stackAlloc 80
    writeVaultTag sbuf
    let signersArr ← Geppetto.Cpi.writeSignerSeeds3 (sbuf + 8) sbuf 5 (LeanSVM.AccountView.keyPtr owner) 32 bump
    Geppetto.System.createPdaAccount sysProg owner vaultState progId VAULT_STATE_SIZE signersArr 1
    pubkeyCopy (LeanSVM.AccountView.dataPtr vaultState + OFF_OWNER) (LeanSVM.AccountView.keyPtr owner)
    LeanSVM.AccountView.writeDataU64 vaultState OFF_UNLOCK_TS unlockTs
    LeanSVM.AccountView.writeDataU8 vaultState OFF_BUMP bump
  else if tag == 1 then
    let (owner, vaultState, vaultAta, destAta, mint, tokProg, _ix, _) ←
      Input.parseStrict6 input ProgramError.invalidAccountData
    Geppetto.AccountView.requireSigner owner
    Geppetto.AccountView.requireOwner vaultState progId
    Geppetto.AccountView.requireDataLen vaultState VAULT_STATE_SIZE
    Geppetto.AccountView.requireWritable vaultAta
    Geppetto.AccountView.requireWritable destAta
    Geppetto.Token.checkProgramOr2022 tokProg
    Geppetto.AccountView.requireMinDataLen mint Geppetto.Token.MINT_LEN
    let ownerOk ← pubkeyEq (LeanSVM.AccountView.dataPtr vaultState + OFF_OWNER) (LeanSVM.AccountView.keyPtr owner)
    Geppetto.require ownerOk ProgramError.missingRequiredSignature
    let unlockTs ← LeanSVM.AccountView.readDataU64 vaultState OFF_UNLOCK_TS
    let nowTs ← Geppetto.Sysvar.Clock.unixTimestamp
    Geppetto.require (nowTs >= unlockTs) (ProgramError.custom 6001)
    let bump ← LeanSVM.AccountView.readDataU8 vaultState OFF_BUMP
    verifyVaultPda (LeanSVM.AccountView.keyPtr vaultState) (LeanSVM.AccountView.keyPtr owner) progId bump
    let (amount, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
    let dec ← Geppetto.Token.mintDecimals mint
    let sbuf ← stackAlloc 80
    writeVaultTag sbuf
    let signersArr ← Geppetto.Cpi.writeSignerSeeds3 (sbuf + 8) sbuf 5 (LeanSVM.AccountView.keyPtr owner) 32 bump
    Geppetto.Token.transferCheckedSigned tokProg vaultAta mint destAta vaultState amount dec signersArr 1
  else
    Geppetto.fail ProgramError.invalidInstructionData

end GeppettoExamples.TokenVault

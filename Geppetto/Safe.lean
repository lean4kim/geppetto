/-
  Geppetto.Safe
  Zero-CU capability-typed account views (`SignerView`, `WritableView`, `EmptyView`,
  `SystemProgView`, `TokenProgView`) with private constructors.

  Because each capability is a single-field structure wrapping `AccountView` (`UInt64`),
  Lean erases the wrapper at sBPF codegen time (0 CU overhead, 0 heap allocation),
  while making missing signer, writable, empty, or program-ID checks a compile error.
-/
import LeanSVM
import Geppetto.Error
import Geppetto.AccountView
import Geppetto.System
import Geppetto.Token
import Geppetto.Pda

namespace Geppetto.Safe

open LeanSVM
open Geppetto

/-- An `AccountView` verified to have `is_signer = true`. Cannot be forged outside `Geppetto.Safe`. -/
structure SignerView where
  private mk ::
  raw : AccountView

/-- An `AccountView` verified to have `is_writable = true`. -/
structure WritableView where
  private mk ::
  raw : AccountView

/-- An `AccountView` verified to be both `is_signer` and `is_writable`. -/
structure MutSignerView where
  private mk ::
  raw : AccountView

@[inline] def MutSignerView.asSigner (v : MutSignerView) : SignerView := ⟨v.raw⟩
@[inline] def MutSignerView.asWritable (v : MutSignerView) : WritableView := ⟨v.raw⟩

/-- An `AccountView` verified to be writable and empty (`data_len = 0`, `lamports = 0`). -/
structure EmptyView where
  private mk ::
  raw : AccountView

/-- An `AccountView` verified to be writable, zero-data (`data_len = 0`), and System-owned
    (allowing preexisting lamports for prefund-safe PDA initialization). -/
structure AllocatableView where
  private mk ::
  raw : AccountView

/-- An `AccountView` verified to be the System Program (`11111111111111111111111111111111`). -/
structure SystemProgView where
  private mk ::
  raw : AccountView

/-- An `AccountView` verified to be SPL Token or Token-2022. -/
structure TokenProgView where
  private mk ::
  raw : AccountView

/-- An `AccountView` verified to be owned by `progId` with exact byte length. -/
structure OwnedView where
  private mk ::
  raw : AccountView

/-- An `AccountView` verified to be a PDA derived from `progId` (distinct from `OwnedView`). -/
structure PdaView where
  private mk ::
  raw : AccountView

/-! ### Capability Constructors (Perform Runtime Check Once) -/

@[inline] def checkSigner (acc : AccountView)
    (err : UInt64 := ProgramError.missingRequiredSignature) : SolanaM SignerView := do
  Geppetto.AccountView.requireNonDup acc
  Geppetto.AccountView.requireSigner acc err
  return ⟨acc⟩

@[inline] def checkWritable (acc : AccountView)
    (err : UInt64 := ProgramError.invalidAccountData) : SolanaM WritableView := do
  Geppetto.AccountView.requireNonDup acc
  Geppetto.AccountView.requireWritable acc err
  return ⟨acc⟩

@[inline] def checkMutSigner (acc : AccountView) : SolanaM MutSignerView := do
  Geppetto.AccountView.requireNonDup acc
  Geppetto.AccountView.requireSigner acc
  Geppetto.AccountView.requireWritable acc
  return ⟨acc⟩

@[inline] def checkEmpty (acc : AccountView) : SolanaM EmptyView := do
  Geppetto.AccountView.requireNonDup acc
  Geppetto.AccountView.requireWritable acc
  Geppetto.AccountView.requireEmpty acc
  return ⟨acc⟩

@[inline] def checkAllocatable (acc : AccountView) : SolanaM AllocatableView := do
  Geppetto.AccountView.requireNonDup acc
  Geppetto.AccountView.requireWritable acc
  Geppetto.AccountView.requireZeroDataSystem acc
  return ⟨acc⟩

@[inline] def checkSystemProg (acc : AccountView) : SolanaM SystemProgView := do
  Geppetto.System.checkProgram acc
  return ⟨acc⟩

@[inline] def checkTokenProg (acc : AccountView) : SolanaM TokenProgView := do
  Geppetto.Token.checkProgram acc
  return ⟨acc⟩

@[inline] def checkTokenOr2022Prog (acc : AccountView) : SolanaM TokenProgView := do
  Geppetto.Token.checkProgramOr2022 acc
  return ⟨acc⟩

@[inline] def checkOwned (acc : AccountView) (progId : Ptr) (space : UInt64) : SolanaM OwnedView := do
  Geppetto.AccountView.requireNonDup acc
  Geppetto.AccountView.requireOwner acc progId
  Geppetto.AccountView.requireDataLen acc space
  return ⟨acc⟩

@[inline] def checkPda2 (acc : AccountView) (progIdPtr s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64) (bump : UInt8) : SolanaM PdaView := do
  Geppetto.AccountView.requireNonDup acc
  Geppetto.Pda.requirePda2 (LeanSVM.AccountView.keyPtr acc) progIdPtr s0Ptr s0Len s1Ptr s1Len bump
  return ⟨acc⟩

@[inline] def checkPda3 (acc : AccountView) (progIdPtr s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64) (s2Ptr : Ptr) (s2Len : UInt64) (bump : UInt8) : SolanaM PdaView := do
  Geppetto.AccountView.requireNonDup acc
  Geppetto.Pda.requirePda3 (LeanSVM.AccountView.keyPtr acc) progIdPtr s0Ptr s0Len s1Ptr s1Len s2Ptr s2Len bump
  return ⟨acc⟩

/-- Verify `acc` is the canonical 2-seed PDA via `sol_try_find_program_address` and return `(PdaView, bump)`. -/
@[inline] def checkCanonicalPda2 (acc : AccountView) (progIdPtr s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64) : SolanaM (PdaView × UInt8) := do
  Geppetto.AccountView.requireNonDup acc
  let bump ← Geppetto.Pda.requireCanonicalPda2 (LeanSVM.AccountView.keyPtr acc) progIdPtr s0Ptr s0Len s1Ptr s1Len
  return (⟨acc⟩, bump)

/-- Verify `acc` is the canonical 3-seed PDA via `sol_try_find_program_address` and return `(PdaView, bump)`. -/
@[inline] def checkCanonicalPda3 (acc : AccountView) (progIdPtr s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64) (s2Ptr : Ptr) (s2Len : UInt64) : SolanaM (PdaView × UInt8) := do
  Geppetto.AccountView.requireNonDup acc
  let bump ← Geppetto.Pda.requireCanonicalPda3 (LeanSVM.AccountView.keyPtr acc) progIdPtr s0Ptr s0Len s1Ptr s1Len s2Ptr s2Len
  return (⟨acc⟩, bump)

/-! ### Capability-Enforced CPIs (Impossible to Call Without Verified Capabilities) -/

/-- Type-safe System transfer: requires verified `SystemProgView`, `MutSignerView`, and `WritableView`. -/
@[inline] def systemTransfer (sysProg : SystemProgView) (fromAcc : MutSignerView)
    (toAcc : WritableView) (lamports : UInt64) : SolanaM Unit :=
  Geppetto.System.transfer sysProg.raw fromAcc.raw toAcc.raw lamports

/-- Type-safe single-CPI PDA `CreateAccount`: requires verified `SystemProgView`, `MutSignerView`,
    and `EmptyView` (making it impossible to skip `requireEmpty`). -/
@[inline] def createAccountSigned (sysProg : SystemProgView) (payer : MutSignerView)
    (newAcc : EmptyView) (lamports space : UInt64) (ownerProgIdPtr : Ptr)
    (signersPtr signersLen : UInt64) : SolanaM Unit :=
  Geppetto.System.createAccountSigned sysProg.raw payer.raw newAcc.raw lamports space ownerProgIdPtr signersPtr signersLen

/-- Type-safe prefund-resilient PDA creation (`Transfer + Allocate + Assign` via live `Rent` sysvar). -/
@[inline] def createPdaAccount (sysProg : SystemProgView) (payer : MutSignerView)
    (newAcc : AllocatableView) (ownerProgIdPtr : Ptr) (space : UInt64)
    (signersPtr signersLen : UInt64) : SolanaM Unit :=
  Geppetto.System.createPdaAccount sysProg.raw payer.raw newAcc.raw ownerProgIdPtr space signersPtr signersLen

/-- Type-safe SPL Token / Token-2022 `TransferChecked`: requires verified `TokenProgView`,
    `WritableView` source/dest, and `SignerView` authority. -/
@[inline] def tokenTransferChecked (tokProg : TokenProgView) (source : WritableView)
    (mint : AccountView) (dest : WritableView) (authority : SignerView)
    (amount : UInt64) (decimals : UInt8) : SolanaM Unit :=
  Geppetto.Token.transferChecked tokProg.raw source.raw mint dest.raw authority.raw amount decimals

/-- Type-safe SPL Token / Token-2022 `Burn`: requires verified `TokenProgView`,
    `WritableView` account/mint, and `SignerView` authority. -/
@[inline] def tokenBurn (tokProg : TokenProgView) (account mint : WritableView)
    (authority : SignerView) (amount : UInt64) : SolanaM Unit :=
  Geppetto.Token.burn tokProg.raw account.raw mint.raw authority.raw amount

/-- Type-safe PDA-signed `TransferChecked`: requires verified `TokenProgView`, `WritableView` source/dest,
    and `OwnedView` PDA authority. -/
@[inline] def tokenTransferCheckedSigned (tokProg : TokenProgView) (source : WritableView)
    (mint : AccountView) (dest : WritableView) (pdaAuthority : OwnedView)
    (amount : UInt64) (decimals : UInt8) (signersPtr signersLen : UInt64) : SolanaM Unit :=
  Geppetto.Token.transferCheckedSigned tokProg.raw source.raw mint dest.raw pdaAuthority.raw amount decimals signersPtr signersLen

/-- Type-safe PDA-signed `MintTo`: requires verified `TokenProgView`, `WritableView` mint/dest,
    and `OwnedView` PDA mint authority. -/
@[inline] def tokenMintToSigned (tokProg : TokenProgView) (mint dest : WritableView)
    (pdaAuthority : OwnedView) (amount : UInt64) (signersPtr signersLen : UInt64) : SolanaM Unit :=
  Geppetto.Token.mintToExec tokProg.raw mint.raw dest.raw pdaAuthority.raw amount signersPtr signersLen

/-- Type-safe SPL Token `CloseAccount` signed by `authority`. -/
@[inline] def tokenCloseAccount (tokProg : TokenProgView) (account dest : WritableView)
    (authority : AccountView) (signersPtr signersLen : UInt64 := 0) : SolanaM Unit :=
  Geppetto.Token.closeAccountExec tokProg.raw account.raw dest.raw authority signersPtr signersLen

/-- Type-safe PDA-signed `TransferChecked` requiring a verified `PdaView` authority. -/
@[inline] def tokenTransferCheckedPda (tokProg : TokenProgView) (source : WritableView)
    (mint : AccountView) (dest : WritableView) (pdaAuthority : PdaView)
    (amount : UInt64) (decimals : UInt8) (signersPtr signersLen : UInt64) : SolanaM Unit :=
  Geppetto.Token.transferCheckedSigned tokProg.raw source.raw mint dest.raw pdaAuthority.raw amount decimals signersPtr signersLen

/-- Type-safe PDA-signed `MintTo` requiring a verified `PdaView` mint authority. -/
@[inline] def tokenMintToPda (tokProg : TokenProgView) (mint dest : WritableView)
    (pdaAuthority : PdaView) (amount : UInt64) (signersPtr signersLen : UInt64) : SolanaM Unit :=
  Geppetto.Token.mintToExec tokProg.raw mint.raw dest.raw pdaAuthority.raw amount signersPtr signersLen

end Geppetto.Safe

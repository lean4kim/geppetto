/-
  Geppetto.Anchor
  Optional Anchor-flavor layer built directly on top of Geppetto's Pinocchio core.
  Provides 8-byte Anchor discriminators, declarative account constraint macros,
  JSON IDL export (`Geppetto.Anchor.Idl`), and zero-heap instruction dispatch.
-/
import LeanSVM
import Geppetto.Error
import Geppetto.AccountView
import Geppetto.Entrypoint
import Geppetto.Anchor.Idl

namespace Geppetto.Anchor

open LeanSVM

/-- Verify an 8-byte Anchor account discriminator at data offset `0`. -/
@[inline] def requireDiscriminator (acc : LeanSVM.AccountView) (disc : UInt64)
    (err : UInt64 := ProgramError.invalidAccountData) : SolanaM Unit := do
  let got ← LeanSVM.AccountView.readDataU64 acc 0
  SolanaM.require (got == disc) err

/-- Write an 8-byte Anchor account discriminator at data offset `0`. -/
@[inline] def writeDiscriminator (acc : LeanSVM.AccountView) (disc : UInt64) : SolanaM Unit :=
  LeanSVM.AccountView.writeDataU64 acc 0 disc

/-- Anchor-style `has_one` check: `acc.data[fieldOff .. fieldOff+32) == target.key`. -/
@[inline] def requireHasOne (acc : LeanSVM.AccountView) (fieldOff : UInt64)
    (target : LeanSVM.AccountView)
    (err : UInt64 := ProgramError.missingRequiredSignature) : SolanaM Unit := do
  let ok ← pubkeyEq (LeanSVM.AccountView.dataPtr acc + fieldOff) (LeanSVM.AccountView.keyPtr target)
  SolanaM.require ok err

/-- Anchor-style `#[account(mut, owner = progId)]` + discriminator + exact size check. -/
@[inline] def requireAccount (acc : LeanSVM.AccountView) (progId : Ptr)
    (space disc : UInt64) : SolanaM Unit := do
  Geppetto.AccountView.requireWritable acc
  Geppetto.AccountView.requireOwner acc progId
  Geppetto.AccountView.requireDataLen acc space
  requireDiscriminator acc disc

/-- Anchor-style `#[account(init_if_empty / zero, mut, owner = progId)]` check. -/
@[inline] def requireUninitializedAccount (acc : LeanSVM.AccountView) (progId : Ptr)
    (space : UInt64) : SolanaM Unit := do
  Geppetto.AccountView.requireWritable acc
  Geppetto.AccountView.requireOwner acc progId
  Geppetto.AccountView.requireDataLen acc space
  let got ← LeanSVM.AccountView.readDataU64 acc 0
  SolanaM.require (got == 0) ProgramError.accountAlreadyInitialized

/-- Split an Anchor 8-byte instruction discriminator and payload. -/
@[inline] def splitIx (ixPtr ixLen : UInt64) : SolanaM (UInt64 × Ptr × UInt64) :=
  Geppetto.Entrypoint.splitTag8 ixPtr ixLen

/-! ### Declarative Anchor-Style Lean 4 Macros (Desugaring to Geppetto Core) -/

/-- `anchor_mut acc` desugars to `Geppetto.AccountView.requireWritable acc`. -/
macro "anchor_mut " acc:term : doElem =>
  `(doElem| Geppetto.AccountView.requireWritable $acc)

/-- `anchor_signer acc` desugars to `Geppetto.AccountView.requireSigner acc`. -/
macro "anchor_signer " acc:term : doElem =>
  `(doElem| Geppetto.AccountView.requireSigner $acc)

/-- `anchor_account acc progId space disc` desugars to `Geppetto.Anchor.requireAccount`. -/
macro "anchor_account " acc:term "," progId:term "," space:term "," disc:term : doElem =>
  `(doElem| Geppetto.Anchor.requireAccount $acc $progId $space $disc)

/-- `anchor_init acc progId space` desugars to `Geppetto.Anchor.requireUninitializedAccount`. -/
macro "anchor_init " acc:term "," progId:term "," space:term : doElem =>
  `(doElem| Geppetto.Anchor.requireUninitializedAccount $acc $progId $space)

/-- `anchor_has_one acc fieldOff target` desugars to `Geppetto.Anchor.requireHasOne`. -/
macro "anchor_has_one " acc:term "," off:term "," target:term : doElem =>
  `(doElem| Geppetto.Anchor.requireHasOne $acc $off $target)

end Geppetto.Anchor

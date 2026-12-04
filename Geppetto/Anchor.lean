/-
  Geppetto.Anchor
  Optional Anchor-flavor layer built directly on top of Geppetto's Pinocchio core.
  Provides 8-byte Anchor discriminators, declarative account constraint helpers,
  and zero-heap instruction dispatch — keeping 0 heap allocations and Pinocchio-grade CUs.
-/
import LeanSVM
import Geppetto.Error
import Geppetto.AccountView
import Geppetto.Entrypoint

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

end Geppetto.Anchor

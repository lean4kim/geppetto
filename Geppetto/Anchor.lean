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
import Geppetto.Verify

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

/-- Declarative Anchor initialization context macro. Generates:
    - `<Name>.idlAccounts` (`IdlAccountMeta` list)
    - `<Name>.validate` (zero-heap Pinocchio account checks)
    - `<Name>.validate_sound` (auto-generated formal security theorem). -/
macro "anchor_init_ctx " ctx:ident "(" acc:ident "," sig:ident "," sz:term ")" : command =>
  let accStr := Lean.quote acc.getId.toString
  let sigStr := Lean.quote sig.getId.toString
  let idlId := Lean.mkIdent (ctx.getId ++ `idlAccounts)
  let valId := Lean.mkIdent (ctx.getId ++ `validate)
  let sndId := Lean.mkIdent (ctx.getId ++ `validate_sound)
  `(def $idlId : List Geppetto.Anchor.Idl.IdlAccountMeta :=
      [ { name := $accStr, writable := true, signer := false },
        { name := $sigStr, writable := false, signer := true } ]
    @[inline] def $valId ($acc $sig : LeanSVM.AccountView) (progId : LeanSVM.Ptr) :
        LeanSVM.SolanaM Unit := do
      Geppetto.Anchor.requireUninitializedAccount $acc progId $sz
      Geppetto.AccountView.requireSigner $sig
    theorem $sndId ($acc $sig : LeanSVM.AccountView) (progId : LeanSVM.Ptr)
        (s s' : LeanSVM.SvmState)
        (h : $valId $acc $sig progId s = .ok () s') :
        s' = s ∧
        s.readU8 ($acc + LeanSVM.ABI.accIsWritableOffset) ≠ 0 ∧
        LeanSVM.Verify.readPubkey s ($acc + LeanSVM.ABI.accOwnerOffset) =
          LeanSVM.Verify.readPubkey s progId ∧
        s.readU64 ($acc + LeanSVM.ABI.accDataLenOffset) = $sz ∧
        s.readU8 ($sig + LeanSVM.ABI.accIsSignerOffset) ≠ 0 := by
      unfold $valId Geppetto.Anchor.requireUninitializedAccount at h
      dsimp only [bind, LeanSVM.SolanaM.bind] at h
      cases hw : Geppetto.AccountView.requireWritable $acc Geppetto.ProgramError.invalidAccountData s with
      | err _ _ => rw [hw] at h; cases h
      | ok _ sw =>
        rw [hw] at h; dsimp only at h
        rcases (Geppetto.Verify.requireWritable_ok_iff _ _ s sw).mp hw with ⟨hsw, hWrt⟩
        rw [hsw] at h
        cases ho : Geppetto.AccountView.requireOwner $acc progId Geppetto.ProgramError.illegalOwner s with
        | err _ _ => rw [ho] at h; cases h
        | ok _ so =>
          rw [ho] at h; dsimp only at h
          rcases (Geppetto.Verify.requireOwner_ok_iff _ _ _ s so).mp ho with ⟨hso, hOwn⟩
          rw [hso] at h
          cases hl : Geppetto.AccountView.requireDataLen $acc $sz
              Geppetto.ProgramError.accountDataTooSmall s with
          | err _ _ => rw [hl] at h; cases h
          | ok _ sl =>
            rw [hl] at h; dsimp only at h
            rcases (Geppetto.Verify.requireDataLen_ok_iff _ _ _ s sl).mp hl with ⟨hsl, hLen⟩
            rw [hsl] at h
            unfold LeanSVM.AccountView.readDataU64 LeanSVM.rawLoadU64 LeanSVM.SolanaM.require at h
            dsimp only at h
            by_cases hz : s.readU64 ($acc + (LeanSVM.ABI.accDataOffset + 0)) = 0
            · have hzT : (s.readU64 ($acc + (LeanSVM.ABI.accDataOffset + 0)) == 0) = true :=
                beq_iff_eq.mpr hz
              rw [hzT] at h; simp [LeanSVM.SolanaM.pure] at h
              rcases (Geppetto.Verify.requireSigner_ok_iff $sig _ s s').mp h with ⟨hs', hSig⟩
              exact ⟨hs', hWrt, hOwn, hLen, hSig⟩
            · have hzF : (s.readU64 ($acc + (LeanSVM.ABI.accDataOffset + 0)) == 0) = false :=
                beq_false_of_ne hz
              rw [hzF] at h; simp [LeanSVM.SolanaM.fail] at h)

/-- Declarative Anchor update context macro (`mut + owner + size + disc + signer + has_one`).
    Generates `<Name>.idlAccounts`, `<Name>.validate`, and `<Name>.validate_sound`! -/
macro "anchor_update_ctx " ctx:ident
    "(" acc:ident "," sig:ident "," sz:term "," disc:term "," authOff:term ")" : command =>
  let accStr := Lean.quote acc.getId.toString
  let sigStr := Lean.quote sig.getId.toString
  let idlId := Lean.mkIdent (ctx.getId ++ `idlAccounts)
  let valId := Lean.mkIdent (ctx.getId ++ `validate)
  let sndId := Lean.mkIdent (ctx.getId ++ `validate_sound)
  `(def $idlId : List Geppetto.Anchor.Idl.IdlAccountMeta :=
      [ { name := $accStr, writable := true, signer := false },
        { name := $sigStr, writable := false, signer := true } ]
    @[inline] def $valId ($acc $sig : LeanSVM.AccountView) (progId : LeanSVM.Ptr) :
        LeanSVM.SolanaM Unit := do
      Geppetto.Anchor.requireAccount $acc progId $sz $disc
      Geppetto.AccountView.requireSigner $sig
      Geppetto.Anchor.requireHasOne $acc $authOff $sig
    theorem $sndId ($acc $sig : LeanSVM.AccountView) (progId : LeanSVM.Ptr)
        (s s' : LeanSVM.SvmState)
        (h : $valId $acc $sig progId s = .ok () s') :
        s' = s ∧
        s.readU8 ($acc + LeanSVM.ABI.accIsWritableOffset) ≠ 0 ∧
        LeanSVM.Verify.readPubkey s ($acc + LeanSVM.ABI.accOwnerOffset) =
          LeanSVM.Verify.readPubkey s progId ∧
        s.readU64 ($acc + LeanSVM.ABI.accDataLenOffset) = $sz ∧
        s.readU64 ($acc + LeanSVM.ABI.accDataOffset) = $disc ∧
        s.readU8 ($sig + LeanSVM.ABI.accIsSignerOffset) ≠ 0 ∧
        LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.dataPtr $acc + $authOff) =
          LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.keyPtr $sig) := by
      unfold $valId Geppetto.Anchor.requireAccount Geppetto.Anchor.requireDiscriminator
        Geppetto.Anchor.requireHasOne at h
      dsimp only [bind, LeanSVM.SolanaM.bind] at h
      cases hw : Geppetto.AccountView.requireWritable $acc Geppetto.ProgramError.invalidAccountData s with
      | err _ _ => rw [hw] at h; cases h
      | ok _ sw =>
        rw [hw] at h; dsimp only at h
        rcases (Geppetto.Verify.requireWritable_ok_iff _ _ s sw).mp hw with ⟨hsw, hWrt⟩
        rw [hsw] at h
        cases ho : Geppetto.AccountView.requireOwner $acc progId Geppetto.ProgramError.illegalOwner s with
        | err _ _ => rw [ho] at h; cases h
        | ok _ so =>
          rw [ho] at h; dsimp only at h
          rcases (Geppetto.Verify.requireOwner_ok_iff _ _ _ s so).mp ho with ⟨hso, hOwn⟩
          rw [hso] at h
          cases hl : Geppetto.AccountView.requireDataLen $acc $sz
              Geppetto.ProgramError.accountDataTooSmall s with
          | err _ _ => rw [hl] at h; cases h
          | ok _ sl =>
            rw [hl] at h; dsimp only at h
            rcases (Geppetto.Verify.requireDataLen_ok_iff _ _ _ s sl).mp hl with ⟨hsl, hLen⟩
            rw [hsl] at h
            unfold LeanSVM.AccountView.readDataU64 LeanSVM.rawLoadU64 LeanSVM.SolanaM.require at h
            dsimp only at h
            by_cases hdisc : s.readU64 ($acc + (LeanSVM.ABI.accDataOffset + 0)) = $disc
            · have hdiscT : (s.readU64 ($acc + (LeanSVM.ABI.accDataOffset + 0)) == $disc) = true :=
                beq_iff_eq.mpr hdisc
              rw [hdiscT] at h; simp [LeanSVM.SolanaM.pure] at h
              cases hs : Geppetto.AccountView.requireSigner $sig
                  Geppetto.ProgramError.missingRequiredSignature s with
              | err _ _ => rw [hs] at h; cases h
              | ok _ ss =>
                rw [hs] at h; dsimp only at h
                rcases (Geppetto.Verify.requireSigner_ok_iff _ _ s ss).mp hs with ⟨hss, hSig⟩
                rw [hss] at h
                cases hpe : LeanSVM.pubkeyEq (LeanSVM.AccountView.dataPtr $acc + $authOff)
                    (LeanSVM.AccountView.keyPtr $sig) s with
                | err _ _ => rw [hpe] at h; cases h
                | ok okAuth sp =>
                  rw [hpe] at h; dsimp only at h
                  have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ okAuth s sp).mp hpe
                  rw [hspec.2] at h
                  cases okAuth
                  · simp [LeanSVM.SolanaM.fail] at h
                  · simp [LeanSVM.SolanaM.pure] at h
                    refine ⟨h.symm, hWrt, hOwn, hLen, ?_, hSig, ?_⟩
                    · simpa using hdisc
                    · exact of_decide_eq_true (by simpa using hspec.1.symm)
            · have hdiscF : (s.readU64 ($acc + (LeanSVM.ABI.accDataOffset + 0)) == $disc) = false :=
                beq_false_of_ne hdisc
              rw [hdiscF] at h; simp [LeanSVM.SolanaM.fail] at h)

end Geppetto.Anchor

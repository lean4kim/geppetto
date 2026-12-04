/-
  GeppettoExamples.Proofs
  End-to-end formal security & correctness theorems for `Counter` and `Escrow`
  built directly on `Geppetto.Verify` and `LeanSVM.Verify`.
-/
import Geppetto.Verify
import GeppettoExamples.Counter
import GeppettoExamples.Escrow
import GeppettoExamples.AnchorCounter

namespace GeppettoExamples.Proofs

open LeanSVM
open LeanSVM.Verify
open Geppetto.Verify

/-! ### 1. Counter Security Theorems -/

/-- `Counter.handleInc` only succeeds if:
    1. `counter` is writable, owned by `progId`, and has exact length `40`
    2. `authority` signed the transaction
    3. `authority`'s pubkey matches the stored authority in `counter[8..40)`. -/
theorem counter_handleInc_security (counter authority : LeanSVM.AccountView) (progId : Ptr)
    (s s' : SvmState)
    (h : GeppettoExamples.Counter.handleInc counter authority progId s = .ok () s') :
    s.readU8 (counter + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (counter + ABI.accOwnerOffset) = readPubkey s progId ∧
    s.readU64 (counter + ABI.accDataLenOffset) = GeppettoExamples.Counter.COUNTER_SIZE ∧
    s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (LeanSVM.AccountView.dataPtr counter + GeppettoExamples.Counter.OFF_AUTHORITY) =
      readPubkey s (LeanSVM.AccountView.keyPtr authority) := by
  unfold GeppettoExamples.Counter.handleInc at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw : Geppetto.AccountView.requireWritable counter Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw] at h; cases h
  | ok _ sw =>
    rw [hw] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff _ _ s sw).mp hw with ⟨hsw, hWritable⟩
    rw [hsw] at h
    cases ho : Geppetto.AccountView.requireOwner counter progId Geppetto.ProgramError.illegalOwner s with
    | err _ _ => rw [ho] at h; cases h
    | ok _ so =>
      rw [ho] at h; dsimp only at h
      rcases (Geppetto.Verify.requireOwner_ok_iff _ _ _ s so).mp ho with ⟨hso, hOwner⟩
      rw [hso] at h
      cases hl : Geppetto.AccountView.requireDataLen counter GeppettoExamples.Counter.COUNTER_SIZE
          Geppetto.ProgramError.accountDataTooSmall s with
      | err _ _ => rw [hl] at h; cases h
      | ok _ sl =>
        rw [hl] at h; dsimp only at h
        rcases (Geppetto.Verify.requireDataLen_ok_iff _ _ _ s sl).mp hl with ⟨hsl, hLen⟩
        rw [hsl] at h
        cases hs : Geppetto.AccountView.requireSigner authority
            Geppetto.ProgramError.missingRequiredSignature s with
        | err _ _ => rw [hs] at h; cases h
        | ok _ ss =>
          rw [hs] at h; dsimp only at h
          rcases (Geppetto.Verify.requireSigner_ok_iff _ _ s ss).mp hs with ⟨hss, hSig⟩
          rw [hss] at h
          cases hpe : pubkeyEq (LeanSVM.AccountView.dataPtr counter + GeppettoExamples.Counter.OFF_AUTHORITY)
              (LeanSVM.AccountView.keyPtr authority) s with
          | err _ _ => rw [hpe] at h; cases h
          | ok okAuth sp =>
            rw [hpe] at h; dsimp only at h
            have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ okAuth s sp).mp hpe
            rw [hspec.2] at h
            cases okAuth
            · unfold Geppetto.require SolanaM.require at h
              simp at h
              unfold SolanaM.fail at h; cases h
            · refine ⟨hWritable, hOwner, hLen, hSig, ?_⟩
              exact of_decide_eq_true (by simpa using hspec.1.symm)

/-- `Counter.handleDec` only succeeds if `counter` is writable, owned by `progId`,
    has length `40`, `authority` signed, and `authority` matches `counter[8..40)`. -/
theorem counter_handleDec_security (counter authority : LeanSVM.AccountView) (progId : Ptr)
    (s s' : SvmState)
    (h : GeppettoExamples.Counter.handleDec counter authority progId s = .ok () s') :
    s.readU8 (counter + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (counter + ABI.accOwnerOffset) = readPubkey s progId ∧
    s.readU64 (counter + ABI.accDataLenOffset) = GeppettoExamples.Counter.COUNTER_SIZE ∧
    s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (LeanSVM.AccountView.dataPtr counter + GeppettoExamples.Counter.OFF_AUTHORITY) =
      readPubkey s (LeanSVM.AccountView.keyPtr authority) := by
  unfold GeppettoExamples.Counter.handleDec at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw : Geppetto.AccountView.requireWritable counter Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw] at h; cases h
  | ok _ sw =>
    rw [hw] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff _ _ s sw).mp hw with ⟨hsw, hWritable⟩
    rw [hsw] at h
    cases ho : Geppetto.AccountView.requireOwner counter progId Geppetto.ProgramError.illegalOwner s with
    | err _ _ => rw [ho] at h; cases h
    | ok _ so =>
      rw [ho] at h; dsimp only at h
      rcases (Geppetto.Verify.requireOwner_ok_iff _ _ _ s so).mp ho with ⟨hso, hOwner⟩
      rw [hso] at h
      cases hl : Geppetto.AccountView.requireDataLen counter GeppettoExamples.Counter.COUNTER_SIZE
          Geppetto.ProgramError.accountDataTooSmall s with
      | err _ _ => rw [hl] at h; cases h
      | ok _ sl =>
        rw [hl] at h; dsimp only at h
        rcases (Geppetto.Verify.requireDataLen_ok_iff _ _ _ s sl).mp hl with ⟨hsl, hLen⟩
        rw [hsl] at h
        cases hs : Geppetto.AccountView.requireSigner authority
            Geppetto.ProgramError.missingRequiredSignature s with
        | err _ _ => rw [hs] at h; cases h
        | ok _ ss =>
          rw [hs] at h; dsimp only at h
          rcases (Geppetto.Verify.requireSigner_ok_iff _ _ s ss).mp hs with ⟨hss, hSig⟩
          rw [hss] at h
          cases hpe : pubkeyEq (LeanSVM.AccountView.dataPtr counter + GeppettoExamples.Counter.OFF_AUTHORITY)
              (LeanSVM.AccountView.keyPtr authority) s with
          | err _ _ => rw [hpe] at h; cases h
          | ok okAuth sp =>
            rw [hpe] at h; dsimp only at h
            have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ okAuth s sp).mp hpe
            rw [hspec.2] at h
            cases okAuth
            · unfold Geppetto.require SolanaM.require at h
              simp at h
              unfold SolanaM.fail at h; cases h
            · refine ⟨hWritable, hOwner, hLen, hSig, ?_⟩
              exact of_decide_eq_true (by simpa using hspec.1.symm)

/-! ### 2. Escrow Security Theorems -/

/-- `Escrow.entrypoint` always rejects empty instruction data (`ixLen = 0`). -/
theorem escrow_entrypoint_rejects_empty_ix (input : Ptr) (s : SvmState)
    (numAccs : UInt64) (cursor ixPtr progId : Ptr) (s1 : SvmState)
    (hHdr : Geppetto.Entrypoint.lazyHeader input s = .ok (numAccs, cursor, ixPtr, 0, progId) s1) :
    ∃ code sErr, GeppettoExamples.Escrow.entrypoint input s = .err code sErr := by
  unfold GeppettoExamples.Escrow.entrypoint
  dsimp only [bind, SolanaM.bind]
  rw [hHdr]
  dsimp only
  unfold Geppetto.Entrypoint.splitTag1
  dsimp only [bind, SolanaM.bind]
  unfold SolanaM.require
  have hlt : ¬ ((0 : UInt64) ≥ 1) := by decide
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold SolanaM.fail
  exact ⟨_, _, rfl⟩

/-- `Escrow.handleRefund` only succeeds if `maker` is a signer and writable, and `escrow` is
    owned by `progId` with exact size `ESCROW_SIZE` (113 bytes). -/
theorem escrow_refund_requires_maker_signer (input progId : Ptr) (s s' : SvmState)
    (h : GeppettoExamples.Escrow.handleRefund input progId s = .ok () s') :
    ∃ maker escrow mintA vault makerAtaA tokProg ix pId s1,
      Input.parseStrict6 input Geppetto.ProgramError.invalidAccountData s =
        .ok (maker, escrow, mintA, vault, makerAtaA, tokProg, ix, pId) s1 ∧
      s1.readU8 (maker + ABI.accIsSignerOffset) ≠ 0 ∧
      s1.readU8 (maker + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s1 (escrow + ABI.accOwnerOffset) = readPubkey s1 progId ∧
      s1.readU64 (escrow + ABI.accDataLenOffset) = GeppettoExamples.Escrow.ESCROW_SIZE := by
  unfold GeppettoExamples.Escrow.handleRefund at h
  dsimp only [bind, SolanaM.bind] at h
  cases hp : Input.parseStrict6 input Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hp] at h; cases h
  | ok res s1 =>
    rcases res with ⟨maker, escrow, mintA, vault, makerAtaA, tokProg, ix, pId⟩
    rw [hp] at h; dsimp only at h
    cases hs : Geppetto.AccountView.requireSigner maker
        Geppetto.ProgramError.missingRequiredSignature s1 with
    | err _ _ => rw [hs] at h; cases h
    | ok _ s2 =>
      rw [hs] at h; dsimp only at h
      rcases (Geppetto.Verify.requireSigner_ok_iff _ _ s1 s2).mp hs with ⟨hs2, hSig⟩
      rw [hs2] at h
      cases hw1 : Geppetto.AccountView.requireWritable maker
          Geppetto.ProgramError.invalidAccountData s1 with
      | err _ _ => rw [hw1] at h; cases h
      | ok _ s3 =>
        rw [hw1] at h; dsimp only at h
        rcases (Geppetto.Verify.requireWritable_ok_iff _ _ s1 s3).mp hw1 with ⟨hs3, hWrtMaker⟩
        rw [hs3] at h
        cases hw2 : Geppetto.AccountView.requireWritable escrow
            Geppetto.ProgramError.invalidAccountData s1 with
        | err _ _ => rw [hw2] at h; cases h
        | ok _ s4 =>
          rw [hw2] at h; dsimp only at h
          rcases (Geppetto.Verify.requireWritable_ok_iff _ _ s1 s4).mp hw2 with ⟨hs4, _⟩
          rw [hs4] at h
          cases ho : Geppetto.AccountView.requireOwner escrow progId
              Geppetto.ProgramError.illegalOwner s1 with
          | err _ _ => rw [ho] at h; cases h
          | ok _ s5 =>
            rw [ho] at h; dsimp only at h
            rcases (Geppetto.Verify.requireOwner_ok_iff _ _ _ s1 s5).mp ho with ⟨hs5, hOwn⟩
            rw [hs5] at h
            cases hl : Geppetto.AccountView.requireDataLen escrow GeppettoExamples.Escrow.ESCROW_SIZE
                Geppetto.ProgramError.accountDataTooSmall s1 with
            | err _ _ => rw [hl] at h; cases h
            | ok _ s6 =>
              rw [hl] at h
              rcases (Geppetto.Verify.requireDataLen_ok_iff _ _ _ s1 s6).mp hl with ⟨_, hLen⟩
              exact ⟨maker, escrow, mintA, vault, makerAtaA, tokProg, ix, pId, s1,
                rfl, hSig, hWrtMaker, hOwn, hLen⟩

/-! ### 3. AnchorCounter Security Theorem -/

/-- `AnchorCounter.increment` enforces writable `counter`, owned by `progId`, exact size `48`,
    matching `ACCOUNT_DISC` at offset `0`, `authority` signer, and `has_one` authority. -/
theorem anchor_counter_increment_security (counter authority : LeanSVM.AccountView) (progId : Ptr)
    (s s' : SvmState)
    (h : GeppettoExamples.AnchorCounter.increment counter authority progId s = .ok () s') :
    s.readU8 (counter + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (counter + ABI.accOwnerOffset) = readPubkey s progId ∧
    s.readU64 (counter + ABI.accDataLenOffset) = GeppettoExamples.AnchorCounter.COUNTER_SIZE ∧
    s.readU64 (counter + ABI.accDataOffset) = GeppettoExamples.AnchorCounter.ACCOUNT_DISC ∧
    s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (LeanSVM.AccountView.dataPtr counter + GeppettoExamples.AnchorCounter.OFF_AUTH) =
      readPubkey s (LeanSVM.AccountView.keyPtr authority) := by
  unfold GeppettoExamples.AnchorCounter.increment Geppetto.Anchor.requireAccount
    Geppetto.Anchor.requireDiscriminator Geppetto.Anchor.requireHasOne at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw : Geppetto.AccountView.requireWritable counter Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw] at h; cases h
  | ok _ sw =>
    rw [hw] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff _ _ s sw).mp hw with ⟨hsw, hWrt⟩
    rw [hsw] at h
    cases ho : Geppetto.AccountView.requireOwner counter progId Geppetto.ProgramError.illegalOwner s with
    | err _ _ => rw [ho] at h; cases h
    | ok _ so =>
      rw [ho] at h; dsimp only at h
      rcases (Geppetto.Verify.requireOwner_ok_iff _ _ _ s so).mp ho with ⟨hso, hOwn⟩
      rw [hso] at h
      cases hl : Geppetto.AccountView.requireDataLen counter GeppettoExamples.AnchorCounter.COUNTER_SIZE
          Geppetto.ProgramError.accountDataTooSmall s with
      | err _ _ => rw [hl] at h; cases h
      | ok _ sl =>
        rw [hl] at h; dsimp only at h
        rcases (Geppetto.Verify.requireDataLen_ok_iff _ _ _ s sl).mp hl with ⟨hsl, hLen⟩
        rw [hsl] at h
        unfold LeanSVM.AccountView.readDataU64 LeanSVM.rawLoadU64 at h
        dsimp only at h
        unfold SolanaM.require at h
        by_cases hdisc : s.readU64 (counter + (ABI.accDataOffset + 0)) = GeppettoExamples.AnchorCounter.ACCOUNT_DISC
        · have hdiscT : (s.readU64 (counter + (ABI.accDataOffset + 0)) ==
              GeppettoExamples.AnchorCounter.ACCOUNT_DISC) = true := beq_iff_eq.mpr hdisc
          rw [hdiscT] at h; simp [SolanaM.pure] at h
          cases hs : Geppetto.AccountView.requireSigner authority
              Geppetto.ProgramError.missingRequiredSignature s with
          | err _ _ => rw [hs] at h; cases h
          | ok _ ss =>
            rw [hs] at h; dsimp only at h
            rcases (Geppetto.Verify.requireSigner_ok_iff _ _ s ss).mp hs with ⟨hss, hSig⟩
            rw [hss] at h
            cases hpe : pubkeyEq (LeanSVM.AccountView.dataPtr counter + GeppettoExamples.AnchorCounter.OFF_AUTH)
                (LeanSVM.AccountView.keyPtr authority) s with
            | err _ _ => rw [hpe] at h; cases h
            | ok okAuth sp =>
              rw [hpe] at h; dsimp only at h
              have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ okAuth s sp).mp hpe
              rw [hspec.2] at h
              cases okAuth
              · simp [SolanaM.fail] at h
              · refine ⟨hWrt, hOwn, hLen, ?_, hSig, ?_⟩
                · simpa using hdisc
                · exact of_decide_eq_true (by simpa using hspec.1.symm)
        · have hdiscF : (s.readU64 (counter + (ABI.accDataOffset + 0)) ==
              GeppettoExamples.AnchorCounter.ACCOUNT_DISC) = false := beq_false_of_ne hdisc
          rw [hdiscF] at h; simp [SolanaM.fail] at h

end GeppettoExamples.Proofs

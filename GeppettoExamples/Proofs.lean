/-
  GeppettoExamples.Proofs
  End-to-end formal security & correctness theorems for `Counter` and `Escrow`
  built directly on `Geppetto.Verify` and `LeanSVM.Verify`.
-/
import Geppetto.Verify
import GeppettoExamples.Counter
import GeppettoExamples.Escrow
import GeppettoExamples.AnchorCounter
import GeppettoExamples.TokenVault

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

/-! ### 3. AnchorCounter Security Theorem (via auto-generated `UpdateCounter.validate_sound`) -/

/-- `AnchorCounter.increment` enforces all `UpdateCounter.validate_sound` invariants in 5 lines! -/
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
  unfold GeppettoExamples.AnchorCounter.increment at h
  dsimp only [bind, SolanaM.bind] at h
  cases hv : GeppettoExamples.AnchorCounter.UpdateCounter.validate counter authority progId s with
  | err _ _ => rw [hv] at h; cases h
  | ok _ sv =>
    rcases (GeppettoExamples.AnchorCounter.UpdateCounter.validate_sound counter authority progId s sv hv)
      with ⟨hWrt, hOwn, hLen, hDisc, hSig, hAuth, _⟩
    exact ⟨hWrt, hOwn, hLen, hDisc, hSig, hAuth⟩


/-! ### 4. TokenVault Timelock & Escrow Non-Zero Invariant Theorems -/

/-- `TokenVault.entrypoint` on `tag = 1` (Withdraw) only succeeds if `owner` signed,
    `vaultState` is owned by `progId` with length `41`, `owner` matches stored owner,
    and `Clock.unixTimestamp >= unlockTs` (timelock cannot be bypassed). -/
theorem tokenVault_withdraw_requires_unlocked_and_owner
    (input : Ptr) (s s' : SvmState)
    (numAccs : UInt64) (cursor ixPtr ixLen progId payloadPtr payloadLen : Ptr) (s1 s2 : SvmState)
    (owner vaultState vaultAta destAta mint tokProg : Ptr) (ix : LeanSVM.ByteSlice) (pId : Ptr)
    (s3 s4 : SvmState) (nowTs : UInt64)
    (hHdr : Geppetto.Entrypoint.lazyHeader input s = .ok (numAccs, cursor, ixPtr, ixLen, progId) s1)
    (hTag : Geppetto.Entrypoint.splitTag1 ixPtr ixLen s1 = .ok (1, payloadPtr, payloadLen) s2)
    (hParse : Input.parseStrict6 input Geppetto.ProgramError.invalidAccountData s2 =
      .ok (owner, vaultState, vaultAta, destAta, mint, tokProg, ix, pId) s3)
    (hClk : Geppetto.Sysvar.Clock.unixTimestamp s3 = .ok nowTs s4)
    (h : GeppettoExamples.TokenVault.entrypoint input s = .ok () s') :
    s3.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s3 (vaultState + ABI.accOwnerOffset) = readPubkey s3 progId ∧
      s3.readU64 (vaultState + ABI.accDataLenOffset) = GeppettoExamples.TokenVault.VAULT_STATE_SIZE ∧
      readPubkey s3 (LeanSVM.AccountView.dataPtr vaultState + GeppettoExamples.TokenVault.OFF_OWNER) =
        readPubkey s3 (LeanSVM.AccountView.keyPtr owner) ∧
      s3.readU64 (vaultState + (ABI.accDataOffset + GeppettoExamples.TokenVault.OFF_UNLOCK_TS)) ≤ nowTs := by
  unfold GeppettoExamples.TokenVault.entrypoint at h
  simp only [Bind.bind, SolanaM.bind] at h
  rw [hHdr] at h; dsimp only at h
  rw [hTag] at h; dsimp only at h
  have h10 : ((1 : UInt8) == 0) = false := rfl
  have h11 : ((1 : UInt8) == 1) = true := rfl
  rw [h10, h11] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  dsimp only [bind, SolanaM.bind] at h
  rw [hParse] at h; dsimp only at h
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireSigner_pure _ _)
    (fun s _ hs => (Geppetto.Verify.requireSigner_ok_iff _ _ s _).mp hs |>.2) h with ⟨hSig, h⟩
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireOwner_pure _ _ _)
    (fun s _ ho => (Geppetto.Verify.requireOwner_ok_iff _ _ _ s _).mp ho |>.2) h with ⟨hOwn, h⟩
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireDataLen_pure _ _ _)
    (fun s _ hl => (Geppetto.Verify.requireDataLen_ok_iff _ _ _ s _).mp hl |>.2) h with ⟨hLen, h⟩
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireWritable_pure _ _)
    (fun _ _ _ => True.intro) h with ⟨_, h⟩
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireWritable_pure _ _)
    (fun _ _ _ => True.intro) h with ⟨_, h⟩
  rcases Geppetto.Verify.seq_unit_ok (PureM.checkTokenOr2022Prog _)
    (fun _ _ _ => True.intro) h with ⟨_, h⟩
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireMinDataLen_pure _ _ _)
    (fun _ _ _ => True.intro) h with ⟨_, h⟩
  cases hpe : pubkeyEq (LeanSVM.AccountView.dataPtr vaultState + GeppettoExamples.TokenVault.OFF_OWNER)
      (LeanSVM.AccountView.keyPtr owner) s3 with
  | err _ _ => rw [hpe] at h; cases h
  | ok okOwner sh =>
    rw [hpe] at h; dsimp only at h
    have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ okOwner s3 sh).mp hpe
    rw [hspec.2] at h
    cases okOwner
    · unfold Geppetto.require SolanaM.require at h; simp [SolanaM.fail] at h
    · unfold Geppetto.require SolanaM.require at h; simp [SolanaM.pure] at h
      unfold LeanSVM.AccountView.readDataU64 LeanSVM.rawLoadU64 at h
      dsimp only at h
      rw [hClk] at h; dsimp only at h
      by_cases hts : s3.readU64 (vaultState + (ABI.accDataOffset + GeppettoExamples.TokenVault.OFF_UNLOCK_TS)) ≤ nowTs
      · exact ⟨hSig, hOwn, hLen, of_decide_eq_true (by simpa using hspec.1.symm), hts⟩
      · simp [hts, SolanaM.fail] at h

private theorem bind_eq_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s sa s' : SvmState} {a : α} {b : β}
    (hm : m s = .ok a sa) (h : (m.bind f) s = .ok b s') : f a sa = .ok b s' := by
  dsimp only [SolanaM.bind] at h; rw [hm] at h; exact h

/-- `Escrow.handleMake` only succeeds if `maker` signed, `escrow` is empty (`data_len = 0, lamports = 0`),
    and both `receive > 0` and `deposit > 0`. -/
theorem escrow_make_requires_nonzero_and_empty (input : Ptr) (payloadPtr payloadLen : UInt64)
    (progId : Ptr) (s s1 s' : SvmState)
    (maker escrow mintA mintB makerAtaA vault sysProg tokProg : Ptr) (ix : LeanSVM.ByteSlice) (pId : Ptr)
    (seed off1 receive off2 deposit off3 off4 : UInt64) (bump : UInt8)
    (hParse : Input.parseStrict8 input Geppetto.ProgramError.invalidAccountData s =
      .ok (maker, escrow, mintA, mintB, makerAtaA, vault, sysProg, tokProg, ix, pId) s1)
    (hr1 : Geppetto.Slice.readU64 payloadPtr payloadLen 0 Geppetto.ProgramError.invalidInstructionData s1 = .ok (seed, off1) s1)
    (hr2 : Geppetto.Slice.readU64 payloadPtr payloadLen off1 Geppetto.ProgramError.invalidInstructionData s1 = .ok (receive, off2) s1)
    (hr3 : Geppetto.Slice.readU64 payloadPtr payloadLen off2 Geppetto.ProgramError.invalidInstructionData s1 = .ok (deposit, off3) s1)
    (hr4 : Geppetto.Slice.readU8 payloadPtr payloadLen off3 Geppetto.ProgramError.invalidInstructionData s1 = .ok (bump, off4) s1)
    (h : GeppettoExamples.Escrow.handleMake input payloadPtr payloadLen progId s = .ok () s') :
    s1.readU8 (maker + ABI.accIsSignerOffset) ≠ 0 ∧
      s1.readU64 (escrow + ABI.accDataLenOffset) = 0 ∧
      s1.readU64 (escrow + ABI.accLamportsOffset) = 0 ∧
      receive > 0 ∧ deposit > 0 := by
  unfold GeppettoExamples.Escrow.handleMake at h
  change (Input.parseStrict8 input Geppetto.ProgramError.invalidAccountData).bind _ s = .ok () s' at h
  have h := bind_eq_ok hParse h
  dsimp only at h
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireSigner_pure _ _)
    (fun s _ hs => (Geppetto.Verify.requireSigner_ok_iff _ _ s _).mp hs |>.2) h with ⟨hSig, h⟩
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireWritable_pure _ _)
    (fun _ _ _ => True.intro) h with ⟨_, h⟩
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireWritable_pure _ _)
    (fun _ _ _ => True.intro) h with ⟨_, h⟩
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireEmpty_pure _ _)
    (fun s _ he => Geppetto.Verify.requireEmpty_ok _ _ s _ he) h with ⟨heEmpty, h⟩
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireWritable_pure _ _)
    (fun _ _ _ => True.intro) h with ⟨_, h⟩
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireWritable_pure _ _)
    (fun _ _ _ => True.intro) h with ⟨_, h⟩
  rcases Geppetto.Verify.seq_unit_ok (PureM.checkSystemProg _)
    (fun _ _ _ => True.intro) h with ⟨_, h⟩
  rcases Geppetto.Verify.seq_unit_ok (PureM.checkTokenOr2022Prog _)
    (fun _ _ _ => True.intro) h with ⟨_, h⟩
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireMinDataLen_pure _ _ _)
    (fun _ _ _ => True.intro) h with ⟨_, h⟩
  rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireMinDataLen_pure _ _ _)
    (fun _ _ _ => True.intro) h with ⟨_, h⟩
  have h := bind_eq_ok hr1 h
  dsimp only at h
  have h := bind_eq_ok hr2 h
  dsimp only at h
  have h := bind_eq_ok hr3 h
  dsimp only at h
  have h := bind_eq_ok hr4 h
  dsimp only at h
  by_cases hnz : (receive > 0 && deposit > 0) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hnz
    exact ⟨hSig, heEmpty.1, heEmpty.2, hnz.1, hnz.2⟩
  · unfold Geppetto.require SolanaM.require at h
    rw [Bool.eq_false_iff.mpr hnz] at h
    simp [Bind.bind, SolanaM.bind, SolanaM.fail] at h

end GeppettoExamples.Proofs

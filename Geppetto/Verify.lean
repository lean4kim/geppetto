import Lean
/-
  Geppetto.Verify
  Composable `LeanSVM.Verify` (`SolanaM`) specification lemmas for Geppetto core primitives:
  - `PureM` state-preservation proofs for `Geppetto.Slice`, `Geppetto.AccountView`, `Geppetto.Entrypoint`
  - Exact value & bounds specs for `Slice.readU8` / `readU64` and `Entrypoint.splitTag1` / `splitTag8`
  - Precondition specs for `requireSigner`, `requireWritable`, `requireOwner`, `requireDataLen`
-/
import LeanSVM.Verify
import Geppetto.Error
import Geppetto.Slice
import Geppetto.AccountView
import Geppetto.Safe
import Geppetto.Entrypoint

namespace Geppetto.Verify

open LeanSVM
open LeanSVM.Verify

/-! ### 1. `PureM` Instances for Geppetto Primitives -/

theorem slice_readU8_pure (base len off err : UInt64) :
    PureM (Geppetto.Slice.readU8 base len off err) := by
  unfold Geppetto.Slice.readU8
  exact PureM.bind (PureM.require _ _) (fun _ =>
    PureM.bind (PureM.rawLoadU8 _) (fun _ => PureM.pure _))

theorem slice_readU16_pure (base len off err : UInt64) :
    PureM (Geppetto.Slice.readU16 base len off err) := by
  unfold Geppetto.Slice.readU16
  exact PureM.bind (PureM.require _ _) (fun _ =>
    PureM.bind (PureM.rawLoadU16 _) (fun _ => PureM.pure _))

theorem slice_readU32_pure (base len off err : UInt64) :
    PureM (Geppetto.Slice.readU32 base len off err) := by
  unfold Geppetto.Slice.readU32
  exact PureM.bind (PureM.require _ _) (fun _ =>
    PureM.bind (PureM.rawLoadU32 _) (fun _ => PureM.pure _))

theorem slice_readU64_pure (base len off err : UInt64) :
    PureM (Geppetto.Slice.readU64 base len off err) := by
  unfold Geppetto.Slice.readU64
  exact PureM.bind (PureM.require _ _) (fun _ =>
    PureM.bind (PureM.rawLoadU64 _) (fun _ => PureM.pure _))

theorem slice_readPubkeyPtr_pure (base len off err : UInt64) :
    PureM (Geppetto.Slice.readPubkeyPtr base len off err) := by
  unfold Geppetto.Slice.readPubkeyPtr
  exact PureM.bind (PureM.require _ _) (fun _ => PureM.pure _)

theorem requireSigner_pure (acc : LeanSVM.AccountView) (err : UInt64) :
    PureM (Geppetto.AccountView.requireSigner acc err) :=
  PureM.requireSigner acc err

theorem requireWritable_pure (acc : LeanSVM.AccountView) (err : UInt64) :
    PureM (Geppetto.AccountView.requireWritable acc err) :=
  PureM.requireWritable acc err

theorem requireOwner_pure (acc : LeanSVM.AccountView) (ownerPtr err : UInt64) :
    PureM (Geppetto.AccountView.requireOwner acc ownerPtr err) := by
  unfold Geppetto.AccountView.requireOwner
  exact PureM.bind (PureM.pubkeyEq _ _) (fun _ => PureM.require _ _)

theorem requireDataLen_pure (acc : LeanSVM.AccountView) (expectedLen err : UInt64) :
    PureM (Geppetto.AccountView.requireDataLen acc expectedLen err) := by
  unfold Geppetto.AccountView.requireDataLen
  exact PureM.bind (PureM.rawLoadU64 _) (fun _ => PureM.require _ _)

theorem requireMinDataLen_pure (acc : LeanSVM.AccountView) (minLen err : UInt64) :
    PureM (Geppetto.AccountView.requireMinDataLen acc minLen err) := by
  unfold Geppetto.AccountView.requireMinDataLen
  exact PureM.bind (PureM.rawLoadU64 _) (fun _ => PureM.require _ _)

theorem splitTag1_pure (ixPtr ixLen : UInt64) :
    PureM (Geppetto.Entrypoint.splitTag1 ixPtr ixLen) := by
  unfold Geppetto.Entrypoint.splitTag1
  exact PureM.bind (PureM.require _ _) (fun _ =>
    PureM.bind (PureM.rawLoadU8 _) (fun _ => PureM.pure _))

theorem splitTag8_pure (ixPtr ixLen : UInt64) :
    PureM (Geppetto.Entrypoint.splitTag8 ixPtr ixLen) := by
  unfold Geppetto.Entrypoint.splitTag8
  exact PureM.bind (PureM.require _ _) (fun _ =>
    PureM.bind (PureM.rawLoadU64 _) (fun _ => PureM.pure _))

/-! ### 2. Exact Value & Precondition Specifications -/

theorem slice_readU8_spec (base len off err : UInt64) (s s' : SvmState) (v : UInt8) (off' : UInt64)
    (h : Geppetto.Slice.readU8 base len off err s = .ok (v, off') s') :
    s' = s ∧ off < len ∧ off' = off + 1 ∧ v = s.readU8 (base + off) := by
  unfold Geppetto.Slice.readU8 at h
  dsimp only [bind, SolanaM.bind] at h
  unfold SolanaM.require at h
  by_cases hlt : off < len
  · simp only [hlt, decide_true, ↓reduceIte] at h
    cases h
    exact ⟨rfl, hlt, rfl, rfl⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    unfold SolanaM.fail at h; cases h

theorem slice_readU64_spec (base len off err : UInt64) (s s' : SvmState) (v off' : UInt64)
    (h : Geppetto.Slice.readU64 base len off err s = .ok (v, off') s') :
    s' = s ∧ off + 8 ≤ len ∧ off' = off + 8 ∧ v = s.readU64 (base + off) := by
  unfold Geppetto.Slice.readU64 at h
  dsimp only [bind, SolanaM.bind] at h
  unfold SolanaM.require at h
  by_cases hok : (off + 8 ≤ len && off ≤ off + 8) = true
  · simp only [hok, ↓reduceIte] at h
    cases h
    have h1 : off + 8 ≤ len := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
    exact ⟨rfl, h1, rfl, rfl⟩
  · simp only [hok] at h
    unfold SolanaM.fail at h; cases h

theorem splitTag1_spec (ixPtr ixLen : UInt64) (s s' : SvmState)
    (tag : UInt8) (pPtr pLen : UInt64)
    (h : Geppetto.Entrypoint.splitTag1 ixPtr ixLen s = .ok (tag, pPtr, pLen) s') :
    s' = s ∧ 1 ≤ ixLen ∧ tag = s.readU8 ixPtr ∧ pPtr = ixPtr + 1 ∧ pLen = ixLen - 1 := by
  unfold Geppetto.Entrypoint.splitTag1 at h
  dsimp only [bind, SolanaM.bind] at h
  unfold SolanaM.require at h
  by_cases hge : ixLen ≥ 1
  · simp only [hge, decide_true, ↓reduceIte] at h
    cases h
    exact ⟨rfl, hge, rfl, rfl, rfl⟩
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    unfold SolanaM.fail at h; cases h

theorem requireSigner_ok_iff (acc : LeanSVM.AccountView) (err : UInt64) (s s' : SvmState) :
    Geppetto.AccountView.requireSigner acc err s = .ok () s' ↔
      s' = s ∧ s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 :=
  (LeanSVM.Verify.requireSigner_ok_iff acc err s s').trans And.comm

theorem requireWritable_ok_iff (acc : LeanSVM.AccountView) (err : UInt64) (s s' : SvmState) :
    Geppetto.AccountView.requireWritable acc err s = .ok () s' ↔
      s' = s ∧ s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 :=
  (LeanSVM.Verify.requireWritable_ok_iff acc err s s').trans And.comm

theorem requireDataLen_ok_iff (acc : LeanSVM.AccountView) (expectedLen err : UInt64) (s s' : SvmState) :
    Geppetto.AccountView.requireDataLen acc expectedLen err s = .ok () s' ↔
      s' = s ∧ s.readU64 (acc + ABI.accDataLenOffset) = expectedLen := by
  unfold Geppetto.AccountView.requireDataLen LeanSVM.AccountView.dataLen
  dsimp only [bind, SolanaM.bind]
  unfold LeanSVM.rawLoadU64 SolanaM.require
  dsimp only
  by_cases heq : s.readU64 (acc + ABI.accDataLenOffset) = expectedLen
  · have hbeq : (s.readU64 (acc + ABI.accDataLenOffset) == expectedLen) = true :=
      beq_iff_eq.mpr heq
    rw [hbeq]
    constructor
    · intro h; cases h; exact ⟨rfl, heq⟩
    · rintro ⟨rfl, _⟩; rfl
  · have hbeq : (s.readU64 (acc + ABI.accDataLenOffset) == expectedLen) = false :=
      beq_false_of_ne heq
    rw [hbeq]
    constructor
    · intro h; unfold SolanaM.fail at h; cases h
    · rintro ⟨_, h2⟩; exact absurd h2 heq

theorem requireOwner_ok_iff (acc : LeanSVM.AccountView) (ownerPtr err : UInt64) (s s' : SvmState) :
    Geppetto.AccountView.requireOwner acc ownerPtr err s = .ok () s' ↔
      s' = s ∧ readPubkey s (acc + ABI.accOwnerOffset) = readPubkey s ownerPtr := by
  unfold Geppetto.AccountView.requireOwner
  dsimp only [bind, SolanaM.bind]
  constructor
  · intro h
    cases hpe : pubkeyEq (LeanSVM.AccountView.ownerPtr acc) ownerPtr s with
    | err _ _ => rw [hpe] at h; cases h
    | ok b sb =>
      rw [hpe] at h
      have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff
        (LeanSVM.AccountView.ownerPtr acc) ownerPtr b s sb).mp hpe
      have hsb : sb = s := hspec.2
      rw [hsb] at h hspec
      unfold SolanaM.require at h
      cases b
      · simp at h
      · simp at h; cases h
        refine ⟨rfl, of_decide_eq_true ?_⟩
        simp only [LeanSVM.AccountView.ownerPtr] at hspec
        exact hspec.1.symm
  · rintro ⟨hs', hpk⟩
    have hpe : pubkeyEq (LeanSVM.AccountView.ownerPtr acc) ownerPtr s = .ok true s :=
      (LeanSVM.Verify.pubkeyEq_ok_iff
        (LeanSVM.AccountView.ownerPtr acc) ownerPtr true s s).mpr
        ⟨(decide_eq_true (by simpa [LeanSVM.AccountView.ownerPtr] using hpk)).symm, rfl⟩
    rw [hs', hpe]; rfl

/-! ### 3. Lamport Transfer, Account Close & Anchor Constraint Specs -/

theorem transferLamports_spec (src dst : LeanSVM.AccountView) (amount : UInt64) (s s' : SvmState)
    (h : Geppetto.AccountView.transferLamports src dst amount s = .ok () s') :
    let srcLam := s.readU64 (src + ABI.accLamportsOffset)
    let dstLam := s.readU64 (dst + ABI.accLamportsOffset)
    amount ≤ srcLam ∧ dstLam.toNat + amount.toNat < UInt64.size := by
  unfold Geppetto.AccountView.transferLamports LeanSVM.AccountView.lamports at h
  dsimp only [bind, SolanaM.bind] at h
  cases hpe : pubkeyEq (LeanSVM.AccountView.keyPtr src) (LeanSVM.AccountView.keyPtr dst) s with
  | err _ _ => rw [hpe] at h; cases h
  | ok same s0 =>
    rw [hpe] at h; dsimp only at h
    have hs0 : s0 = s := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ same s s0).mp hpe |>.2
    rw [hs0] at h
    cases same
    · simp only [Bool.not_false, ↓reduceIte, SolanaM.require, SolanaM.pure] at h
      unfold LeanSVM.rawLoadU64 at h
      dsimp only at h
      by_cases hge : s.readU64 (src + ABI.accLamportsOffset) ≥ amount
      · have hgeT : decide (s.readU64 (src + ABI.accLamportsOffset) ≥ amount) = true := decide_eq_true hge
        rw [hgeT] at h; simp [SolanaM.pure] at h
        cases hadd : checkedAdd64 (s.readU64 (dst + ABI.accLamportsOffset)) amount s with
        | err _ _ => rw [hadd] at h; cases h
        | ok newDst sadd =>
          rw [hadd] at h
          have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newDst s sadd).mp hadd
          exact ⟨hge, hspec.1⟩
      · have hgeF : decide (s.readU64 (src + ABI.accLamportsOffset) ≥ amount) = false :=
          decide_eq_false hge
        rw [hgeF] at h; simp [SolanaM.fail] at h
    · simp [SolanaM.require, SolanaM.fail] at h

theorem close_requires_writable_and_no_overflow (target recipient : LeanSVM.AccountView)
    (s s' : SvmState)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s.readU8 (target + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU8 (recipient + ABI.accIsWritableOffset) ≠ 0 ∧
    (s.readU64 (recipient + ABI.accLamportsOffset)).toNat +
      (s.readU64 (target + ABI.accLamportsOffset)).toNat < UInt64.size := by
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, hWt⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, hWr⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            exact ⟨hWt, hWr, hspec.1⟩
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h


/-! ### 4. Composable `seq_unit_ok` Combinator for Variadic Context Proofs -/

theorem seq_unit_ok {m1 m2 : SolanaM Unit} {P : SvmState → Prop}
    (hp : PureM m1)
    (hs : ∀ s s', m1 s = .ok () s' → P s)
    {s s' : SvmState} (h : (m1 >>= fun _ => m2) s = .ok () s') :
    P s ∧ m2 s = .ok () s' := by
  change SolanaM.bind m1 (fun _ => m2) s = .ok () s' at h
  unfold SolanaM.bind at h
  cases hm1 : m1 s with
  | err _ _ => rw [hm1] at h; cases h
  | ok u s1 =>
    rw [hm1] at h
    have hs1 : s1 = s := hp s u s1 hm1
    rw [hs1] at hm1 h
    exact ⟨hs s s hm1, h⟩

theorem requireEmpty_pure (acc : LeanSVM.AccountView) (err : UInt64) :
    PureM (Geppetto.AccountView.requireEmpty acc err) := by
  unfold AccountView.requireEmpty LeanSVM.AccountView.dataLen LeanSVM.AccountView.lamports
  exact PureM.bind (PureM.rawLoadU64 _) (fun _ =>
    PureM.bind (PureM.rawLoadU64 _) (fun _ => PureM.require _ _))

theorem requireEmpty_ok (acc : LeanSVM.AccountView) (err : UInt64) (s s' : SvmState)
    (h : AccountView.requireEmpty acc err s = .ok () s') :
    s.readU64 (acc + ABI.accDataLenOffset) = 0 ∧
    s.readU64 (acc + ABI.accLamportsOffset) = 0 := by
  unfold AccountView.requireEmpty LeanSVM.AccountView.dataLen LeanSVM.AccountView.lamports at h
  dsimp only [bind, SolanaM.bind] at h
  unfold LeanSVM.rawLoadU64 SolanaM.require at h
  dsimp only at h
  by_cases hok : (s.readU64 (acc + ABI.accDataLenOffset) == 0 &&
      s.readU64 (acc + ABI.accLamportsOffset) == 0) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hok
    exact hok
  · rw [Bool.eq_false_iff.mpr hok] at h; simp [SolanaM.fail] at h


/-! ### 5. `solana_vc` & `solana_bind` Verification Condition Tactic -/


theorem requireZeroDataSystem_pure (acc : LeanSVM.AccountView) (err : UInt64) :
    PureM (Geppetto.AccountView.requireZeroDataSystem acc err) := by
  unfold AccountView.requireZeroDataSystem LeanSVM.AccountView.dataLen
  exact PureM.bind (PureM.rawLoadU64 _) (fun _ =>
    PureM.bind (LeanSVM.Verify.PureM.loadU64 _ 0) (fun _ =>
      PureM.bind (LeanSVM.Verify.PureM.loadU64 _ 8) (fun _ =>
        PureM.bind (LeanSVM.Verify.PureM.loadU64 _ 16) (fun _ =>
          PureM.bind (LeanSVM.Verify.PureM.loadU64 _ 24) (fun _ => PureM.require _ _)))))

theorem requireZeroDataSystem_ok (acc : LeanSVM.AccountView) (err : UInt64) (s s' : SvmState)
    (h : AccountView.requireZeroDataSystem acc err s = .ok () s') :
    s.readU64 (acc + ABI.accDataLenOffset) = 0 ∧
    s.readU64 (acc + ABI.accOwnerOffset) = 0 ∧
    s.readU64 (acc + (ABI.accOwnerOffset + 8)) = 0 ∧
    s.readU64 (acc + (ABI.accOwnerOffset + 16)) = 0 ∧
    s.readU64 (acc + (ABI.accOwnerOffset + 24)) = 0 := by
  unfold AccountView.requireZeroDataSystem LeanSVM.AccountView.dataLen LeanSVM.AccountView.ownerPtr at h
  dsimp only [bind, SolanaM.bind] at h
  unfold LeanSVM.loadU64 at h
  unfold LeanSVM.rawLoadU64 SolanaM.require at h
  dsimp only at h
  by_cases hok : ((((s.readU64 (acc + ABI.accDataLenOffset) == 0 &&
      s.readU64 (acc + ABI.accOwnerOffset + 0) == 0) &&
      s.readU64 (acc + ABI.accOwnerOffset + 8) == 0) &&
      s.readU64 (acc + ABI.accOwnerOffset + 16) == 0) &&
      s.readU64 (acc + ABI.accOwnerOffset + 24) == 0) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hok
    exact ⟨hok.1.1.1.1, by simpa using hok.1.1.1.2, by simpa [UInt64.add_assoc] using hok.1.1.2,
      by simpa [UInt64.add_assoc] using hok.1.2, by simpa [UInt64.add_assoc] using hok.2⟩
  · rw [Bool.eq_false_iff.mpr hok] at h; simp [SolanaM.fail] at h

theorem requireNonDup_pure (acc : LeanSVM.AccountView) (err : UInt64) :
    PureM (Geppetto.AccountView.requireNonDup acc err) := by
  unfold Geppetto.AccountView.requireNonDup LeanSVM.AccountView.requireNonDup
  exact PureM.bind (PureM.rawLoadU8 _) (fun _ => PureM.require _ _)

theorem safe_checkAllocatable_pure (acc : LeanSVM.AccountView) :
    PureM (Geppetto.Safe.checkAllocatable acc) := by
  unfold Geppetto.Safe.checkAllocatable
  exact PureM.bind (requireNonDup_pure acc _) (fun _ =>
    PureM.bind (requireWritable_pure acc _) (fun _ =>
      PureM.bind (requireZeroDataSystem_pure acc _) (fun _ => PureM.pure _)))

theorem safe_checkAllocatable_ok (acc : LeanSVM.AccountView)
    (v : Geppetto.Safe.AllocatableView) (s s' : SvmState)
    (h : Geppetto.Safe.checkAllocatable acc s = .ok v s') :
    s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU64 (acc + ABI.accDataLenOffset) = 0 ∧
    s.readU64 (acc + ABI.accOwnerOffset) = 0 ∧ v.raw = acc := by
  unfold Geppetto.Safe.checkAllocatable at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases hd : Geppetto.AccountView.requireNonDup acc ProgramError.invalidAccountData s with
  | err _ _ => rw [hd] at h; cases h
  | ok _ s0 =>
    rw [hd] at h; dsimp only at h
    have hs0 : s0 = s := requireNonDup_pure acc _ s () s0 hd
    rw [hs0] at h
    cases hw : Geppetto.AccountView.requireWritable acc ProgramError.invalidAccountData s with
    | err _ _ => rw [hw] at h; cases h
    | ok _ s1 =>
      rw [hw] at h; dsimp only at h
      rcases (requireWritable_ok_iff acc _ s s1).mp hw with ⟨rfl, hWrt⟩
      cases hz : Geppetto.AccountView.requireZeroDataSystem acc ProgramError.accountAlreadyInitialized s1 with
      | err _ _ => rw [hz] at h; cases h
      | ok _ s2 =>
        rw [hz] at h; simp only [Pure.pure, SolanaM.pure] at h
        cases h
        rcases requireZeroDataSystem_ok acc _ s1 s' hz with ⟨hLen, hOwn0, _⟩
        exact ⟨hWrt, hLen, hOwn0, rfl⟩


theorem safe_checkSigner_pure (acc : LeanSVM.AccountView) (err : UInt64) :
    PureM (Geppetto.Safe.checkSigner acc err) := by
  unfold Geppetto.Safe.checkSigner
  exact PureM.bind (requireNonDup_pure acc _) (fun _ =>
    PureM.bind (requireSigner_pure acc err) (fun _ => PureM.pure _))

theorem safe_checkWritable_pure (acc : LeanSVM.AccountView) (err : UInt64) :
    PureM (Geppetto.Safe.checkWritable acc err) := by
  unfold Geppetto.Safe.checkWritable
  exact PureM.bind (requireNonDup_pure acc _) (fun _ =>
    PureM.bind (requireWritable_pure acc err) (fun _ => PureM.pure _))

theorem safe_checkEmpty_pure (acc : LeanSVM.AccountView) :
    PureM (Geppetto.Safe.checkEmpty acc) := by
  unfold Geppetto.Safe.checkEmpty
  exact PureM.bind (requireNonDup_pure acc _) (fun _ =>
    PureM.bind (requireWritable_pure acc _) (fun _ =>
      PureM.bind (requireEmpty_pure acc _) (fun _ => PureM.pure _)))

theorem safe_checkSystemProg_pure (acc : LeanSVM.AccountView) :
    PureM (Geppetto.Safe.checkSystemProg acc) := by
  unfold Geppetto.Safe.checkSystemProg
  exact PureM.bind (LeanSVM.Verify.PureM.checkSystemProg acc) (fun _ => PureM.pure _)

theorem safe_checkTokenProg_pure (acc : LeanSVM.AccountView) :
    PureM (Geppetto.Safe.checkTokenProg acc) := by
  unfold Geppetto.Safe.checkTokenProg
  exact PureM.bind (LeanSVM.Verify.PureM.checkTokenProg acc) (fun _ => PureM.pure _)

theorem safe_checkTokenOr2022Prog_pure (acc : LeanSVM.AccountView) :
    PureM (Geppetto.Safe.checkTokenOr2022Prog acc) := by
  unfold Geppetto.Safe.checkTokenOr2022Prog
  exact PureM.bind (LeanSVM.Verify.PureM.checkTokenOr2022Prog acc) (fun _ => PureM.pure _)

theorem seq_val_ok {α : Type} {m1 : SolanaM α} {m2 : α → SolanaM Unit}
    {P : SvmState → α → Prop}
    (hp : PureM m1)
    (hs : ∀ s s' r, m1 s = .ok r s' → P s r)
    {s s' : SvmState} (h : (m1 >>= m2) s = .ok () s') :
    ∃ r, P s r ∧ m2 r s = .ok () s' := by
  change SolanaM.bind m1 m2 s = .ok () s' at h
  unfold SolanaM.bind at h
  cases hm1 : m1 s with
  | err _ _ => rw [hm1] at h; cases h
  | ok r s1 =>
    rw [hm1] at h
    have hs1 : s1 = s := hp s r s1 hm1
    rw [hs1] at hm1 h
    exact ⟨r, hs s s r hm1, h⟩

theorem safe_checkMutSigner_pure (acc : LeanSVM.AccountView) :
    PureM (Geppetto.Safe.checkMutSigner acc) := by
  unfold Geppetto.Safe.checkMutSigner
  exact PureM.bind (requireNonDup_pure acc _) (fun _ =>
    PureM.bind (requireSigner_pure acc _) (fun _ =>
      PureM.bind (requireWritable_pure acc _) (fun _ => PureM.pure _)))

theorem safe_checkOwned_pure (acc : LeanSVM.AccountView) (progId : Ptr) (space : UInt64) :
    PureM (Geppetto.Safe.checkOwned acc progId space) := by
  unfold Geppetto.Safe.checkOwned
  exact PureM.bind (requireNonDup_pure acc _) (fun _ =>
    PureM.bind (requireOwner_pure acc progId _) (fun _ =>
      PureM.bind (requireDataLen_pure acc space _) (fun _ => PureM.pure _)))

theorem safe_checkSigner_ok (acc : LeanSVM.AccountView) (err : UInt64)
    (v : Geppetto.Safe.SignerView) (s s' : SvmState)
    (h : Geppetto.Safe.checkSigner acc err s = .ok v s') :
    s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∧ v.raw = acc := by
  unfold Geppetto.Safe.checkSigner at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases hd : Geppetto.AccountView.requireNonDup acc ProgramError.invalidAccountData s with
  | err _ _ => rw [hd] at h; cases h
  | ok _ s0 =>
    rw [hd] at h; dsimp only at h
    have hs0 : s0 = s := requireNonDup_pure acc _ s () s0 hd
    rw [hs0] at h
    cases hr : Geppetto.AccountView.requireSigner acc err s with
    | err _ _ => rw [hr] at h; cases h
    | ok _ sr =>
      rw [hr] at h
      simp only [Pure.pure, SolanaM.pure] at h
      cases h
      exact ⟨(requireSigner_ok_iff acc err s s').mp hr |>.2, rfl⟩

theorem safe_checkWritable_ok (acc : LeanSVM.AccountView) (err : UInt64)
    (v : Geppetto.Safe.WritableView) (s s' : SvmState)
    (h : Geppetto.Safe.checkWritable acc err s = .ok v s') :
    s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ v.raw = acc := by
  unfold Geppetto.Safe.checkWritable at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases hd : Geppetto.AccountView.requireNonDup acc ProgramError.invalidAccountData s with
  | err _ _ => rw [hd] at h; cases h
  | ok _ s0 =>
    rw [hd] at h; dsimp only at h
    have hs0 : s0 = s := requireNonDup_pure acc _ s () s0 hd
    rw [hs0] at h
    cases hr : Geppetto.AccountView.requireWritable acc err s with
    | err _ _ => rw [hr] at h; cases h
    | ok _ sr =>
      rw [hr] at h
      simp only [Pure.pure, SolanaM.pure] at h
      cases h
      exact ⟨(requireWritable_ok_iff acc err s s').mp hr |>.2, rfl⟩

theorem safe_checkMutSigner_ok (acc : LeanSVM.AccountView)
    (v : Geppetto.Safe.MutSignerView) (s s' : SvmState)
    (h : Geppetto.Safe.checkMutSigner acc s = .ok v s') :
    s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ v.raw = acc := by
  unfold Geppetto.Safe.checkMutSigner at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases hd : Geppetto.AccountView.requireNonDup acc ProgramError.invalidAccountData s with
  | err _ _ => rw [hd] at h; cases h
  | ok _ s0 =>
    rw [hd] at h; dsimp only at h
    have hs0 : s0 = s := requireNonDup_pure acc _ s () s0 hd
    rw [hs0] at h
    cases hs : Geppetto.AccountView.requireSigner acc ProgramError.missingRequiredSignature s with
    | err _ _ => rw [hs] at h; cases h
    | ok _ s1 =>
      rw [hs] at h; dsimp only at h
      rcases (requireSigner_ok_iff acc _ s s1).mp hs with ⟨rfl, hSig⟩
      cases hw : Geppetto.AccountView.requireWritable acc ProgramError.invalidAccountData s1 with
      | err _ _ => rw [hw] at h; cases h
      | ok _ s2 =>
        rw [hw] at h; simp only [Pure.pure, SolanaM.pure] at h
        cases h
        exact ⟨hSig, (requireWritable_ok_iff acc _ s1 s').mp hw |>.2, rfl⟩

theorem safe_checkEmpty_ok (acc : LeanSVM.AccountView)
    (v : Geppetto.Safe.EmptyView) (s s' : SvmState)
    (h : Geppetto.Safe.checkEmpty acc s = .ok v s') :
    s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU64 (acc + ABI.accDataLenOffset) = 0 ∧
    s.readU64 (acc + ABI.accLamportsOffset) = 0 ∧ v.raw = acc := by
  unfold Geppetto.Safe.checkEmpty at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases hd : Geppetto.AccountView.requireNonDup acc ProgramError.invalidAccountData s with
  | err _ _ => rw [hd] at h; cases h
  | ok _ s0 =>
    rw [hd] at h; dsimp only at h
    have hs0 : s0 = s := requireNonDup_pure acc _ s () s0 hd
    rw [hs0] at h
    cases hw : Geppetto.AccountView.requireWritable acc ProgramError.invalidAccountData s with
    | err _ _ => rw [hw] at h; cases h
    | ok _ s1 =>
      rw [hw] at h; dsimp only at h
      rcases (requireWritable_ok_iff acc _ s s1).mp hw with ⟨rfl, hWrt⟩
      cases he : Geppetto.AccountView.requireEmpty acc ProgramError.accountAlreadyInitialized s1 with
      | err _ _ => rw [he] at h; cases h
      | ok _ s2 =>
        rw [he] at h; simp only [Pure.pure, SolanaM.pure] at h
        cases h
        rcases requireEmpty_ok acc _ s1 s' he with ⟨hLen, hLamp⟩
        exact ⟨hWrt, hLen, hLamp, rfl⟩

theorem safe_checkOwned_ok (acc : LeanSVM.AccountView) (progId : Ptr) (space : UInt64)
    (v : Geppetto.Safe.OwnedView) (s s' : SvmState)
    (h : Geppetto.Safe.checkOwned acc progId space s = .ok v s') :
    readPubkey s (acc + ABI.accOwnerOffset) = readPubkey s progId ∧
    s.readU64 (acc + ABI.accDataLenOffset) = space ∧ v.raw = acc := by
  unfold Geppetto.Safe.checkOwned at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases hd : Geppetto.AccountView.requireNonDup acc ProgramError.invalidAccountData s with
  | err _ _ => rw [hd] at h; cases h
  | ok _ s0 =>
    rw [hd] at h; dsimp only at h
    have hs0 : s0 = s := requireNonDup_pure acc _ s () s0 hd
    rw [hs0] at h
    cases ho : Geppetto.AccountView.requireOwner acc progId ProgramError.illegalOwner s with
    | err _ _ => rw [ho] at h; cases h
    | ok _ s1 =>
      rw [ho] at h; dsimp only at h
      rcases (requireOwner_ok_iff acc progId _ s s1).mp ho with ⟨rfl, hOwn⟩
      cases hl : Geppetto.AccountView.requireDataLen acc space ProgramError.accountDataTooSmall s1 with
      | err _ _ => rw [hl] at h; cases h
      | ok _ s2 =>
        rw [hl] at h; simp only [Pure.pure, SolanaM.pure] at h
        cases h
        exact ⟨hOwn, (requireDataLen_ok_iff acc space _ s1 s').mp hl |>.2, rfl⟩

theorem safe_checkSystemProg_raw (acc : LeanSVM.AccountView)
    (v : Geppetto.Safe.SystemProgView) (s s' : SvmState)
    (h : Geppetto.Safe.checkSystemProg acc s = .ok v s') : v.raw = acc := by
  unfold Geppetto.Safe.checkSystemProg at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases hc : Geppetto.System.checkProgram acc s with
  | err _ _ => rw [hc] at h; cases h
  | ok _ s1 => rw [hc] at h; simp only [Pure.pure, SolanaM.pure] at h; cases h; rfl

theorem safe_checkTokenProg_raw (acc : LeanSVM.AccountView)
    (v : Geppetto.Safe.TokenProgView) (s s' : SvmState)
    (h : Geppetto.Safe.checkTokenProg acc s = .ok v s') : v.raw = acc := by
  unfold Geppetto.Safe.checkTokenProg at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases hc : Geppetto.Token.checkProgram acc s with
  | err _ _ => rw [hc] at h; cases h
  | ok _ s1 => rw [hc] at h; simp only [Pure.pure, SolanaM.pure] at h; cases h; rfl

theorem safe_checkTokenOr2022Prog_raw (acc : LeanSVM.AccountView)
    (v : Geppetto.Safe.TokenProgView) (s s' : SvmState)
    (h : Geppetto.Safe.checkTokenOr2022Prog acc s = .ok v s') : v.raw = acc := by
  unfold Geppetto.Safe.checkTokenOr2022Prog at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases hc : Geppetto.Token.checkProgramOr2022 acc s with
  | err _ _ => rw [hc] at h; cases h
  | ok _ s1 => rw [hc] at h; simp only [Pure.pure, SolanaM.pure] at h; cases h; rfl

theorem requireOwnedByTokenProgram_pure (acc : LeanSVM.AccountView) :
    PureM (Geppetto.Token.requireOwnedByTokenProgram acc) := by
  unfold Geppetto.Token.requireOwnedByTokenProgram
  exact PureM.bind (LeanSVM.Verify.PureM.loadU64 _ 0) (fun _ =>
    PureM.bind (LeanSVM.Verify.PureM.loadU64 _ 8) (fun _ =>
      PureM.bind (LeanSVM.Verify.PureM.loadU64 _ 16) (fun _ =>
        PureM.bind (LeanSVM.Verify.PureM.loadU64 _ 24) (fun _ => PureM.require _ _))))

theorem requireMintInitialized_pure (mintAcc : LeanSVM.AccountView) :
    PureM (Geppetto.Token.requireMintInitialized mintAcc) := by
  unfold Geppetto.Token.requireMintInitialized LeanSVM.AccountView.readDataU8
  exact PureM.bind (requireOwnedByTokenProgram_pure mintAcc) (fun _ =>
    PureM.bind (requireDataLen_pure mintAcc _ _) (fun _ =>
      PureM.bind (PureM.rawLoadU8 _) (fun _ => PureM.require _ _)))

theorem requireAccountInitialized_pure (tokenAcc : LeanSVM.AccountView) :
    PureM (Geppetto.Token.requireAccountInitialized tokenAcc) := by
  unfold Geppetto.Token.requireAccountInitialized LeanSVM.AccountView.readDataU8
  exact PureM.bind (requireOwnedByTokenProgram_pure tokenAcc) (fun _ =>
    PureM.bind (requireDataLen_pure tokenAcc _ _) (fun _ =>
      PureM.bind (PureM.rawLoadU8 _) (fun _ => PureM.require _ _)))

theorem requireVaultClean_pure (tokenAcc : LeanSVM.AccountView) (mPtr oPtr : Ptr) :
    PureM (Geppetto.Token.requireVaultClean tokenAcc mPtr oPtr) := by
  unfold Geppetto.Token.requireVaultClean
  exact PureM.bind (requireAccountInitialized_pure tokenAcc) (fun _ =>
    PureM.bind (PureM.pubkeyEq _ _) (fun _ =>
      PureM.bind (PureM.require _ _) (fun _ =>
        PureM.bind (PureM.pubkeyEq _ _) (fun _ =>
          PureM.bind (PureM.require _ _) (fun _ =>
            PureM.bind (LeanSVM.Verify.PureM.loadU32 _ 72) (fun _ =>
              PureM.bind (PureM.require _ _) (fun _ =>
                PureM.bind (LeanSVM.Verify.PureM.loadU32 _ 129) (fun _ => PureM.require _ _))))))))

/-- Step past a single `SolanaM.bind` in O(1) without unfolding or traversing the continuation `f`. -/
theorem bind_eq_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s sa s' : SvmState} {a : α} {b : β}
    (hm : m s = .ok a sa) (h : (m >>= f) s = .ok b s') : f a sa = .ok b s' := by
  change SolanaM.bind m f s = .ok b s' at h
  unfold SolanaM.bind at h
  rw [hm] at h
  exact h

theorem require_pure (cond : Bool) (err : UInt64) : PureM (Geppetto.require cond err) :=
  PureM.require cond err

theorem require_ok (cond : Bool) (err : UInt64) (s s' : SvmState)
    (h : Geppetto.require cond err s = .ok () s') : cond = true := by
  unfold Geppetto.require SolanaM.require at h
  cases cond
  · simp [SolanaM.fail] at h
  · rfl

/-- Step past a single known monadic call `hm : m s = .ok a sa` in hypothesis `h`. -/
macro "solana_bind " h:ident " with " hm:term : tactic =>
  `(tactic| (have $h := Geppetto.Verify.bind_eq_ok $hm $h; try dsimp only at $h:ident))

/-- Inspect the head constant of `m1` in `h : (m1 >>= _) _ = .ok () _` without `whnf` unfolding,
    and peel that exact guard in O(1). -/
elab "solana_vc_step " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let lctx ← Lean.MonadLCtx.getLCtx
  let some ldecl := lctx.findFromUserName? h.getId
    | Lean.Meta.throwTacticEx `solana_vc_step (← Lean.Elab.Tactic.getMainGoal) m!"unknown hypothesis {h}"
  let ty ← Lean.instantiateMVars ldecl.type
  -- Expect `Eq (Bind.bind m1 _ _) _`
  let some (_, lhs, _) := ty.eq?
    | Lean.Elab.throwUnsupportedSyntax
  let lhsFn := lhs.getAppFn
  let args := lhs.getAppArgs
  -- `(Bind.bind ... m1 f) s` -> `lhs` is `Bind.bind` applied to `[m, inst, α, β, m1, f, s]`
  let some m1 := (if lhsFn.isConstOf ``Bind.bind && args.size >= 5 then some args[4]!
                  else if lhsFn.isConstOf ``LeanSVM.SolanaM.bind && args.size >= 3 then some args[2]!
                  else none)
    | Lean.Elab.throwUnsupportedSyntax
  let head := m1.getAppFn.constName?
  match head with
  | some ``Geppetto.AccountView.requireSigner =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireSigner_pure _ _)
        (fun s _ hs => (Geppetto.Verify.requireSigner_ok_iff _ _ s _).mp hs |>.2) $h with ⟨_, $h⟩))
  | some ``Geppetto.AccountView.requireWritable =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireWritable_pure _ _)
        (fun s _ hw => (Geppetto.Verify.requireWritable_ok_iff _ _ s _).mp hw |>.2) $h with ⟨_, $h⟩))
  | some ``Geppetto.AccountView.requireOwner =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireOwner_pure _ _ _)
        (fun s _ ho => (Geppetto.Verify.requireOwner_ok_iff _ _ _ s _).mp ho |>.2) $h with ⟨_, $h⟩))
  | some ``Geppetto.AccountView.requireDataLen =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireDataLen_pure _ _ _)
        (fun s _ hl => (Geppetto.Verify.requireDataLen_ok_iff _ _ _ s _).mp hl |>.2) $h with ⟨_, $h⟩))
  | some ``Geppetto.AccountView.requireEmpty =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireEmpty_pure _ _)
        (fun s _ he => Geppetto.Verify.requireEmpty_ok _ _ s _ he) $h with ⟨_, $h⟩))
  | some ``Geppetto.AccountView.requireMinDataLen =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireMinDataLen_pure _ _ _)
        (fun _ _ _ => True.intro) $h with ⟨_, $h⟩))
  | some `Geppetto.System.checkProgram =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (LeanSVM.Verify.PureM.checkSystemProg _)
        (fun _ _ _ => True.intro) $h with ⟨_, $h⟩))
  | some `Geppetto.Token.checkProgram =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (LeanSVM.Verify.PureM.checkTokenProg _)
        (fun _ _ _ => True.intro) $h with ⟨_, $h⟩))
  | some `Geppetto.Token.checkProgramOr2022 =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (LeanSVM.Verify.PureM.checkTokenOr2022Prog _)
        (fun _ _ _ => True.intro) $h with ⟨_, $h⟩))
  | some ``Geppetto.Token.requireMintInitialized =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireMintInitialized_pure _)
        (fun _ _ _ => True.intro) $h with ⟨_, $h⟩))
  | some ``Geppetto.Token.requireAccountInitialized =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireAccountInitialized_pure _)
        (fun _ _ _ => True.intro) $h with ⟨_, $h⟩))
  | some ``Geppetto.Token.requireVaultClean =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireVaultClean_pure _ _ _)
        (fun _ _ _ => True.intro) $h with ⟨_, $h⟩))
  | some ``Geppetto.require =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.require_pure _ _)
        (fun s _ hr => Geppetto.Verify.require_ok _ _ s _ hr) $h with ⟨_, $h⟩))
  | some ``Geppetto.AccountView.requireNonDup =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rcases Geppetto.Verify.seq_unit_ok (Geppetto.Verify.requireNonDup_pure _ _)
        (fun _ _ _ => True.intro) $h with ⟨_, $h⟩))
  | some ``Geppetto.Safe.checkSigner =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      (rcases Geppetto.Verify.seq_val_ok (Geppetto.Verify.safe_checkSigner_pure _ _)
        (fun s _ v hs => Geppetto.Verify.safe_checkSigner_ok _ _ v s _ hs) $h with ⟨_v, ⟨_, _hraw⟩, $h⟩
       try simp only [_hraw] at $h:ident)))
  | some ``Geppetto.Safe.checkWritable =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      (rcases Geppetto.Verify.seq_val_ok (Geppetto.Verify.safe_checkWritable_pure _ _)
        (fun s _ v hw => Geppetto.Verify.safe_checkWritable_ok _ _ v s _ hw) $h with ⟨_v, ⟨_, _hraw⟩, $h⟩
       try simp only [_hraw] at $h:ident)))
  | some ``Geppetto.Safe.checkMutSigner =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      (rcases Geppetto.Verify.seq_val_ok (Geppetto.Verify.safe_checkMutSigner_pure _)
        (fun s _ v hm => Geppetto.Verify.safe_checkMutSigner_ok _ v s _ hm) $h with ⟨_v, ⟨_, _, _hraw⟩, $h⟩
       try simp only [_hraw] at $h:ident)))
  | some ``Geppetto.Safe.checkEmpty =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      (rcases Geppetto.Verify.seq_val_ok (Geppetto.Verify.safe_checkEmpty_pure _)
        (fun s _ v he => Geppetto.Verify.safe_checkEmpty_ok _ v s _ he) $h with ⟨_v, ⟨_, _, _, _hraw⟩, $h⟩
       try simp only [_hraw] at $h:ident)))
  | some ``Geppetto.Safe.checkAllocatable =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      (rcases Geppetto.Verify.seq_val_ok (Geppetto.Verify.safe_checkAllocatable_pure _)
        (fun s _ v ha => Geppetto.Verify.safe_checkAllocatable_ok _ v s _ ha) $h with ⟨_v, ⟨_, _, _, _hraw⟩, $h⟩
       try simp only [_hraw] at $h:ident)))
  | some ``Geppetto.Safe.checkOwned =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      (rcases Geppetto.Verify.seq_val_ok (Geppetto.Verify.safe_checkOwned_pure _ _ _)
        (fun s _ v ho => Geppetto.Verify.safe_checkOwned_ok _ _ _ v s _ ho) $h with ⟨_v, ⟨_, _, _hraw⟩, $h⟩
       try simp only [_hraw] at $h:ident)))
  | some ``Geppetto.Safe.checkSystemProg =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      (rcases Geppetto.Verify.seq_val_ok (Geppetto.Verify.safe_checkSystemProg_pure _)
        (fun _ _ v hs => Geppetto.Verify.safe_checkSystemProg_raw _ v _ _ hs) $h with ⟨_v, _hraw, $h⟩
       try simp only [_hraw] at $h:ident)))
  | some ``Geppetto.Safe.checkTokenProg =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      (rcases Geppetto.Verify.seq_val_ok (Geppetto.Verify.safe_checkTokenProg_pure _)
        (fun _ _ v ht => Geppetto.Verify.safe_checkTokenProg_raw _ v _ _ ht) $h with ⟨_v, _hraw, $h⟩
       try simp only [_hraw] at $h:ident)))
  | some ``Geppetto.Safe.checkTokenOr2022Prog =>
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      (rcases Geppetto.Verify.seq_val_ok (Geppetto.Verify.safe_checkTokenOr2022Prog_pure _)
        (fun _ _ v ht => Geppetto.Verify.safe_checkTokenOr2022Prog_raw _ v _ _ ht) $h with ⟨_v, _hraw, $h⟩
       try simp only [_hraw] at $h:ident)))
  | _ => Lean.Meta.throwTacticEx `solana_vc_step (← Lean.Elab.Tactic.getMainGoal) m!"unrecognized step head: {head}"

/-- Repeatedly peel all leading pure guards off `h` in O(1) per step without touching the continuation. -/
macro "solana_vc " h:ident : tactic =>
  `(tactic| repeat solana_vc_step $h)


theorem readDataU64_ok_iff (acc : LeanSVM.AccountView) (off v : UInt64) (s s' : SvmState) :
    LeanSVM.AccountView.readDataU64 acc off s = .ok v s' ↔
      v = s.readU64 (acc + (ABI.accDataOffset + off)) ∧ s' = s := by
  unfold LeanSVM.AccountView.readDataU64 LeanSVM.rawLoadU64
  exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨hv, hs⟩ => by subst hv; subst hs; rfl⟩

theorem writeDataU64_ok_iff (acc : LeanSVM.AccountView) (off v : UInt64) (u : Unit) (s s' : SvmState) :
    LeanSVM.AccountView.writeDataU64 acc off v s = .ok u s' ↔
      s' = s.writeU64 (acc + (ABI.accDataOffset + off)) v := by
  unfold LeanSVM.AccountView.writeDataU64
  exact LeanSVM.Verify.rawStoreU64_ok_iff _ v u s s'

end Geppetto.Verify

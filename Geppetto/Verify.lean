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
  unfold LeanSVM.rawLoadU64 at h
  dsimp only at h
  unfold SolanaM.require at h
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
      unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
      dsimp only at h
      cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
          (s.readU64 (target + ABI.accLamportsOffset)) s with
      | err _ _ => rw [hadd] at h; cases h
      | ok newRec sadd =>
        have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
        exact ⟨hWt, hWr, hspec.1⟩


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

end Geppetto.Verify

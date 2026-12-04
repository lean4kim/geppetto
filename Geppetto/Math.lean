/-
  Geppetto.Math
  Zero-heap 64-bit / 128-bit arithmetic primitives for sBPF (`checkedMul64`, `mulDiv64`, `isqrt64`)
  with formally verified overflow, `mulDiv64_spec`, and AMM constant-product (`x * y >= k`) theorems.
-/
import LeanSVM
import Geppetto.Error

namespace Geppetto.Math

open LeanSVM
open Geppetto

/-- Termination lemma for countdown `UInt64` loops: `x != 0 → (x - 1).toNat < x.toNat`. -/
theorem ui64_sub_one_lt {x : UInt64} (h : ¬(x == 0) = true) : (x - 1).toNat < x.toNat := by
  have hx0 : x ≠ 0 := fun h0 => by subst h0; simp at h
  have hpos : x.toNat ≠ 0 := fun h0 => by
    apply hx0
    cases x with | ofBitVec bv =>
      congr 1; exact BitVec.eq_of_toNat_eq (by simpa using h0)
  have hle : (1 : UInt64) ≤ x :=
    UInt64.le_iff_toBitVec_le.mpr (BitVec.le_def.mpr (by change 1 ≤ x.toNat; omega))
  rw [UInt64.toNat_sub_of_le x 1 hle]
  change x.toNat - 1 < x.toNat
  omega

/-- Termination lemma for countdown `UInt8` loops (e.g. PDA bump search): `x != 0 → (x - 1).toNat < x.toNat`. -/
theorem ui8_sub_one_lt {x : UInt8} (h : ¬(x == 0) = true) : (x - 1).toNat < x.toNat := by
  have hx0 : x ≠ 0 := fun h0 => by subst h0; simp at h
  have hpos : x.toNat ≠ 0 := fun h0 => by
    apply hx0
    cases x with | ofBitVec bv =>
      congr 1; exact BitVec.eq_of_toNat_eq (by simpa using h0)
  have hle : (1 : UInt8) ≤ x :=
    UInt8.le_iff_toBitVec_le.mpr (BitVec.le_def.mpr (by change 1 ≤ x.toNat; omega))
  rw [UInt8.toNat_sub_of_le x 1 hle]
  change x.toNat - 1 < x.toNat
  omega

/-- Termination lemma for count-up `UInt64` loops: `i < n → n.toNat - (i + 1).toNat < n.toNat - i.toNat`. -/
theorem ui64_add_one_lt {i n : UInt64} (h : i < n) : n.toNat - (i + 1).toNat < n.toNat - i.toNat := by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hsz : n.toNat < UInt64.size := n.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- 128-bit by 64-bit long division step for `0 < hi < d`. -/
def div128Loop (step : UInt64) (hi lo d q : UInt64) : UInt64 :=
  if step == 0 then q
  else
    let topBit := hi >>> 63
    let hi' := (hi <<< 1) ||| (lo >>> 63)
    let lo' := lo <<< 1
    let q'  := q <<< 1
    if topBit != 0 || hi' >= d then
      div128Loop (step - 1) (hi' - d) lo' d (q' ||| 1)
    else
      div128Loop (step - 1) hi' lo' d q'
termination_by step.toNat
decreasing_by all_goals exact ui64_sub_one_lt (fun h0 => by simp_all)

/-- 64×64 → 128-bit unsigned multiplication returning `(hi, lo)`. -/
@[inline] def mul128 (a b : UInt64) : UInt64 × UInt64 :=
  let mask32 : UInt64 := 0xffffffff
  let aLo := a &&& mask32
  let aHi := a >>> 32
  let bLo := b &&& mask32
  let bHi := b >>> 32
  let p0  := aLo * bLo
  let p1  := aLo * bHi
  let p2  := aHi * bLo
  let p3  := aHi * bHi
  let mid := (p0 >>> 32) + (p1 &&& mask32) + (p2 &&& mask32)
  let lo  := (p0 &&& mask32) ||| (mid <<< 32)
  let hi  := p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)
  (hi, lo)

/-- Exact `(a * b) / d` using 128-bit intermediate `(hi, lo)` without overflow. -/
@[noinline] def mulDiv64 (a b d : UInt64) : SolanaM UInt64 := do
  Geppetto.require (d > 0) ProgramError.arithmeticOverflow
  let (hi, lo) := mul128 a b
  if hi == 0 then
    return lo / d
  else do
    Geppetto.require (hi < d) ProgramError.arithmeticOverflow
    return div128Loop 64 hi lo d 0

/-- Integer square root `floor(sqrt(x))` via Newton's method for `x : UInt64`. -/
def isqrtLoop (n x prev : UInt64) (fuel : UInt64) : UInt64 :=
  if fuel == 0 || x >= prev then prev
  else
    let next := (x + n / x) >>> 1
    isqrtLoop n next x (fuel - 1)
termination_by fuel.toNat
decreasing_by all_goals exact ui64_sub_one_lt (fun h0 => by simp_all)

@[noinline] def isqrt64 (n : UInt64) : UInt64 :=
  if n == 0 then 0
  else if n < 4 then 1
  else
    let init := (n >>> 1) + 1
    let x1   := (init + n / init) >>> 1
    isqrtLoop n x1 init 64

/-- Checked 64-bit multiplication `a * b` with division-free `< 2^32` fast path. -/
@[inline] def checkedMul64 (a b : UInt64) : SolanaM UInt64 := do
  if (a ||| b) >>> 32 == 0 then return a * b
  else if a == 0 || b == 0 then return 0
  else do
    let res := a * b
    Geppetto.require (res / a == b) ProgramError.arithmeticOverflow
    return res

/-! ### Formal Verification Theorems -/

/-- `checkedMul64` never mutates `SvmState` and returns the exact mathematical product `a * b`. -/
theorem checkedMul64_spec (a b : UInt64) (res : UInt64) (s s' : SvmState)
    (h : checkedMul64 a b s = .ok res s') :
    s' = s ∧ res.toNat = a.toNat * b.toNat := by
  unfold checkedMul64 at h
  by_cases h32 : ((a ||| b) >>> 32 == 0) = true
  · simp [h32, Pure.pure, SolanaM.pure] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have h0 : (a ||| b) >>> 32 = 0 := by simpa using h32
    have htn : (a.toNat ||| b.toNat) / 2 ^ 32 = 0 := by
      have h1 := congrArg UInt64.toNat h0
      simp only [UInt64.toNat_shiftRight, UInt64.toNat_or, Nat.shiftRight_eq_div_pow] at h1
      simpa using h1
    have hor : (a.toNat ||| b.toNat) < 2 ^ 32 := by omega
    have ha : a.toNat < 2 ^ 32 := by
      have hle : a.toNat ≤ (a.toNat ||| b.toNat) := Nat.left_le_or
      omega
    have hb : b.toNat < 2 ^ 32 := by
      have hle : b.toNat ≤ (a.toNat ||| b.toNat) := Nat.right_le_or
      omega
    rw [UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt (by
      have : a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
      simpa using this)
  · simp [h32] at h
    by_cases hz : a = 0 ∨ b = 0
    · simp [hz, Pure.pure, SolanaM.pure] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      rcases hz with rfl | rfl <;> simp
    · simp [hz] at h
      unfold Geppetto.require SolanaM.require at h
      by_cases heq : (a * b) / a = b
      · simp [heq, Functor.map, SolanaM.bind, SolanaM.pure] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨rfl, ?_⟩
        have hdiv : (a * b).toNat / a.toNat = b.toNat := by
          have h2 := congrArg UInt64.toNat heq
          simpa [UInt64.toNat_div] using h2
        have hle : (a * b).toNat ≤ a.toNat * b.toNat := by
          rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
        have hge : a.toNat * b.toNat ≤ (a * b).toNat := by
          rw [← hdiv, Nat.mul_comm]
          exact Nat.div_mul_le_self _ _
        omega
      · simp [heq, Functor.map, SolanaM.bind, SolanaM.fail] at h

/-- Fee-netted swap input never exceeds raw `amountIn` when `feeBps ≤ 10000`. -/
theorem amm_fee_le_input (amountIn feeBps : Nat) (hf : feeBps ≤ 10000) :
    (amountIn * (10000 - feeBps)) / 10000 ≤ amountIn := by
  have h1 : amountIn * (10000 - feeBps) ≤ amountIn * 10000 :=
    Nat.mul_le_mul_left amountIn (by omega)
  exact Nat.div_le_of_le_mul (by omega)

/-- Constant-product AMM swap invariant:
    For any positive reserves `(resIn, resOut)` and fee-netted input `amountInNet ≤ amountIn`,
    floor-dividing `amountOut = (amountInNet * resOut) / (resIn + amountInNet)` guarantees:
    1. `amountOut ≤ resOut` (pool cannot be drained), and
    2. `(resIn + amountIn) * (resOut - amountOut) ≥ resIn * resOut` (`k_after ≥ k_before`). -/
theorem amm_swap_preserves_k (resIn resOut amountIn amountInNet : Nat)
    (hNet : amountInNet ≤ amountIn) :
    let amountOut := (amountInNet * resOut) / (resIn + amountInNet)
    amountOut ≤ resOut ∧ (resIn + amountIn) * (resOut - amountOut) ≥ resIn * resOut := by
  intro amountOut
  have hmul_le : amountOut * (resIn + amountInNet) ≤ amountInNet * resOut :=
    Nat.div_mul_le_self (amountInNet * resOut) (resIn + amountInNet)
  have hout_le : amountOut ≤ resOut := by
    by_cases hden : resIn + amountInNet = 0
    · simp [amountOut, hden]
    · have h1 : amountInNet * resOut ≤ (resIn + amountInNet) * resOut :=
        Nat.mul_le_mul_right resOut (Nat.le_add_left amountInNet resIn)
      exact Nat.div_le_of_le_mul h1
  refine ⟨hout_le, ?_⟩
  have hstep1 : (resIn + amountInNet) * (resOut - amountOut) ≥ resIn * resOut := by
    rw [Nat.mul_sub_left_distrib, Nat.add_mul]
    have hcomm : (resIn + amountInNet) * amountOut ≤ amountInNet * resOut := by
      rw [Nat.mul_comm]; exact hmul_le
    omega
  have hstep2 : (resIn + amountInNet) * (resOut - amountOut) ≤
      (resIn + amountIn) * (resOut - amountOut) :=
    Nat.mul_le_mul_right (resOut - amountOut) (Nat.add_le_add_left hNet resIn)
  omega

/-- `mulDiv64` never mutates `SvmState`. -/
theorem mulDiv64_pure (a b d : UInt64) : LeanSVM.Verify.PureM (mulDiv64 a b d) := by
  unfold mulDiv64
  apply LeanSVM.Verify.PureM.bind (LeanSVM.Verify.PureM.require _ _)
  intro _
  dsimp only
  split
  · exact LeanSVM.Verify.PureM.pure _
  · exact LeanSVM.Verify.PureM.bind (LeanSVM.Verify.PureM.require _ _) (fun _ => LeanSVM.Verify.PureM.pure _)

private theorem u64_and_mask32 (x : UInt64) :
    (x &&& (0xffffffff : UInt64)).toNat = x.toNat % 2 ^ 32 := by
  have h : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := rfl
  rw [UInt64.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_shr32 (x : UInt64) :
    (x >>> (32 : UInt64)).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]

private theorem u64_lo_or_shl32 (x y : UInt64) :
    ((x &&& (0xffffffff : UInt64)) ||| (y <<< (32 : UInt64))).toNat =
      x.toNat % 2 ^ 32 + (y.toNat % 2 ^ 32) * 2 ^ 32 := by
  have hor : ((x &&& (0xffffffff : UInt64)) ||| (y <<< (32 : UInt64))) =
      (x &&& (0xffffffff : UInt64)) + (y <<< (32 : UInt64)) := by
    apply UInt64.toBitVec_inj.mp
    symm
    apply BitVec.add_eq_or_of_and_eq_zero
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hlt : i < 32
    · have hge : ¬(32 ≤ i) := by omega
      simp [hge]
    · have hmask : (4294967295#64).getLsbD i = false := by
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : (2 ^ 32 : Nat) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        have hlt2 : 4294967295 < 2 ^ i := by omega
        rw [Nat.div_eq_of_lt hlt2]
      simp [hmask]
  rw [hor, UInt64.toNat_add, u64_and_mask32, UInt64.toNat_shiftLeft]
  have h32 : UInt64.toNat 32 % 64 = 32 := rfl
  rw [h32, Nat.shiftLeft_eq]
  have hmod : (y.toNat * 2 ^ 32) % 2 ^ 64 = (y.toNat % 2 ^ 32) * 2 ^ 32 := by
    have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := rfl
    rw [h64, Nat.mul_mod_mul_right]
  rw [hmod]
  have hsz : UInt64.size = 2 ^ 64 := rfl
  have hx : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hy : y.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  exact Nat.mod_eq_of_lt (by omega)

/-- Exact 128-bit product identity for `mul128`: `hi * 2^64 + lo = a * b`. -/
theorem mul128_exact (a b : UInt64) :
    (mul128 a b).1.toNat * 2 ^ 64 + (mul128 a b).2.toNat = a.toNat * b.toNat := by
  unfold mul128
  dsimp only
  let aLo := a &&& (0xffffffff : UInt64)
  let aHi := a >>> 32
  let bLo := b &&& (0xffffffff : UInt64)
  let bHi := b >>> 32
  let p0  := aLo * bLo
  let p1  := aLo * bHi
  let p2  := aHi * bLo
  let p3  := aHi * bHi
  let mid := (p0 >>> 32) + (p1 &&& (0xffffffff : UInt64)) + (p2 &&& (0xffffffff : UInt64))
  let lo  := (p0 &&& (0xffffffff : UInt64)) ||| (mid <<< 32)
  let hi  := p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)
  have ha_lt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb_lt : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have haLo : aLo.toNat = a.toNat % 2 ^ 32 := u64_and_mask32 a
  have haHi : aHi.toNat = a.toNat / 2 ^ 32 := u64_shr32 a
  have hbLo : bLo.toNat = b.toNat % 2 ^ 32 := u64_and_mask32 b
  have hbHi : bHi.toNat = b.toNat / 2 ^ 32 := u64_shr32 b
  have ha_lt32_lo : aLo.toNat < 2 ^ 32 := by omega
  have ha_lt32_hi : aHi.toNat < 2 ^ 32 := by omega
  have hb_lt32_lo : bLo.toNat < 2 ^ 32 := by omega
  have hb_lt32_hi : bHi.toNat < 2 ^ 32 := by omega
  have hp0 : p0.toNat = aLo.toNat * bLo.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by have := Nat.mul_lt_mul_of_lt_of_lt ha_lt32_lo hb_lt32_lo; simpa using this)
  have hp1 : p1.toNat = aLo.toNat * bHi.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by have := Nat.mul_lt_mul_of_lt_of_lt ha_lt32_lo hb_lt32_hi; simpa using this)
  have hp2 : p2.toNat = aHi.toNat * bLo.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by have := Nat.mul_lt_mul_of_lt_of_lt ha_lt32_hi hb_lt32_lo; simpa using this)
  have hp3 : p3.toNat = aHi.toNat * bHi.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by have := Nat.mul_lt_mul_of_lt_of_lt ha_lt32_hi hb_lt32_hi; simpa using this)
  have hp0_le : p0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    rw [hp0]; exact Nat.mul_le_mul (by omega) (by omega)
  have hp1_le : p1.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    rw [hp1]; exact Nat.mul_le_mul (by omega) (by omega)
  have hp2_le : p2.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    rw [hp2]; exact Nat.mul_le_mul (by omega) (by omega)
  have hp3_le : p3.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    rw [hp3]; exact Nat.mul_le_mul (by omega) (by omega)
  have hmid : mid.toNat = p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32 := by
    dsimp only [mid]
    rw [UInt64.toNat_add, UInt64.toNat_add, u64_shr32, u64_and_mask32, u64_and_mask32]
    have hsz : UInt64.size = 2 ^ 64 := rfl
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hlo : lo.toNat = p0.toNat % 2 ^ 32 + (mid.toNat % 2 ^ 32) * 2 ^ 32 := u64_lo_or_shl32 p0 mid
  have hhi : hi.toNat = p3.toNat + p1.toNat / 2 ^ 32 + p2.toNat / 2 ^ 32 + mid.toNat / 2 ^ 32 := by
    dsimp only [hi]
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, u64_shr32, u64_shr32, u64_shr32]
    have hsz : UInt64.size = 2 ^ 64 := rfl
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have ha_eq : a.toNat = aHi.toNat * 2 ^ 32 + aLo.toNat := by omega
  have hb_eq : b.toNat = bHi.toNat * 2 ^ 32 + bLo.toNat := by omega
  have hab : a.toNat * b.toNat =
      p3.toNat * 2 ^ 64 + (p1.toNat + p2.toNat) * 2 ^ 32 + p0.toNat := by
    rw [ha_eq, hb_eq, hp0, hp1, hp2, hp3]
    have t1 : (aHi.toNat * 2 ^ 32) * (bHi.toNat * 2 ^ 32) = (aHi.toNat * bHi.toNat) * 2 ^ 64 := by
      have h64 : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := rfl
      calc (aHi.toNat * 2 ^ 32) * (bHi.toNat * 2 ^ 32)
          = aHi.toNat * (2 ^ 32 * (bHi.toNat * 2 ^ 32)) := Nat.mul_assoc _ _ _
        _ = aHi.toNat * (bHi.toNat * (2 ^ 32 * 2 ^ 32)) := by rw [Nat.mul_left_comm (2 ^ 32) bHi.toNat (2 ^ 32)]
        _ = (aHi.toNat * bHi.toNat) * 2 ^ 64 := by rw [h64, ← Nat.mul_assoc]
    have t2 : aLo.toNat * (bHi.toNat * 2 ^ 32) = (aLo.toNat * bHi.toNat) * 2 ^ 32 :=
      (Nat.mul_assoc _ _ _).symm
    have t3 : (aHi.toNat * 2 ^ 32) * bLo.toNat = (aHi.toNat * bLo.toNat) * 2 ^ 32 := by
      rw [Nat.mul_right_comm]
    simp only [Nat.add_mul, Nat.mul_add, t1, t2, t3]
    omega
  rw [hab, hhi, hlo]
  omega

/-- Fast-path exactness of `mulDiv64`: when `a * b < 2^64`, `mulDiv64 a b d` returns `(a * b) / d`
    without mutating state. -/
theorem mulDiv64_fast_spec (a b d q : UInt64) (s s' : SvmState)
    (hNoOverflow : a.toNat * b.toNat < 2 ^ 64)
    (h : mulDiv64 a b d s = .ok q s') :
    s' = s ∧ d.toNat > 0 ∧ q.toNat = (a.toNat * b.toNat) / d.toNat := by
  have hex := mul128_exact a b
  have hhi0 : (mul128 a b).1 = 0 := by
    have hhiNat : (mul128 a b).1.toNat = 0 := by omega
    cases h1 : (mul128 a b).1 with | ofBitVec bv =>
      rw [h1] at hhiNat
      congr 1; exact BitVec.eq_of_toNat_eq (by simpa using hhiNat)
  have hlo_eq : (mul128 a b).2.toNat = a.toNat * b.toNat := by
    rw [hhi0] at hex; simpa using hex
  unfold mulDiv64 at h
  simp only [Geppetto.require, SolanaM.require, Bind.bind, SolanaM.bind] at h
  by_cases hd : d > 0
  · have hdt : decide (d > 0) = true := decide_eq_true hd
    rw [hdt] at h
    simp only [↓reduceIte, SolanaM.pure, hhi0, beq_self_eq_true, Pure.pure] at h
    cases h
    refine ⟨rfl, UInt64.lt_iff_toNat_lt.mp hd, ?_⟩
    rw [UInt64.toNat_div, hlo_eq]
  · have hdf : decide (d > 0) = false := decide_eq_false hd
    rw [hdf] at h; simp [SolanaM.fail] at h

private theorem u64_shr63 (x : UInt64) : (x >>> 63).toNat = x.toNat / 2 ^ 63 := by
  rw [UInt64.toNat_shiftRight]
  have h63 : UInt64.toNat 63 % 64 = 63 := rfl
  rw [h63, Nat.shiftRight_eq_div_pow]

private theorem u64_shl1 (x : UInt64) : (x <<< 1).toNat = (x.toNat * 2) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft]
  have h1 : UInt64.toNat 1 % 64 = 1 := rfl
  rw [h1, Nat.shiftLeft_eq]

private theorem u64_shl1_or_shr63 (hi lo : UInt64) :
    ((hi <<< 1) ||| (lo >>> 63)).toNat = (hi.toNat * 2) % 2 ^ 64 + lo.toNat / 2 ^ 63 := by
  have hor : ((hi <<< 1) ||| (lo >>> 63)) = (hi <<< 1) + (lo >>> 63) := by
    symm
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_or]
    apply BitVec.add_eq_or_of_and_eq_zero
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    simp only [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h0 : i = 0
    · subst h0; simp
    · simp
      intro _ _ _
      exact BitVec.getLsbD_of_ge _ _ (by omega)
  rw [hor, UInt64.toNat_add, u64_shl1, u64_shr63]
  have hsz : UInt64.size = 2 ^ 64 := rfl
  have hlo_lt : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
  have heven : (hi.toNat * 2) % 2 ^ 64 ≤ 2 ^ 64 - 2 := by omega
  have hbit_le : lo.toNat / 2 ^ 63 ≤ 1 := by omega
  exact Nat.mod_eq_of_lt (by omega)

private theorem u64_shl1_or_one (q : UInt64) (hq : q.toNat < 2 ^ 63) :
    ((q <<< 1) ||| 1).toNat = q.toNat * 2 + 1 := by
  have hor : ((q <<< 1) ||| (1 : UInt64)) = (q <<< 1) + 1 := by
    symm
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_or]
    apply BitVec.add_eq_or_of_and_eq_zero
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    simp only [UInt64.toBitVec_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h0 : i = 0
    · subst h0; simp
    · have h1 : (1#64).getLsbD i = false := by
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : (2 : Nat) ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ i)
        rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hpow)]
      simp [h1]
  rw [hor, UInt64.toNat_add, u64_shl1]
  have hsz : UInt64.size = 2 ^ 64 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem div128Loop_spec_aux : ∀ (k : Nat) (step hi lo d q : UInt64),
    step.toNat = k →
    k ≤ 64 →
    d.toNat > 0 →
    hi.toNat < d.toNat →
    q.toNat * 2 ^ k * d.toNat + hi.toNat * 2 ^ k + lo.toNat / 2 ^ (64 - k) < 2 ^ 64 * d.toNat →
    (div128Loop step hi lo d q).toNat =
      (q.toNat * 2 ^ k * d.toNat + hi.toNat * 2 ^ k + lo.toNat / 2 ^ (64 - k)) / d.toNat := by
  intro k
  induction k with
  | zero =>
    intro step hi lo d q hstep _ hd hhi _
    have hs0 : step = 0 := by
      cases step with | ofBitVec bv =>
        congr 1; exact BitVec.eq_of_toNat_eq (by simpa using hstep)
    rw [div128Loop]; simp [hs0]
    have hlo_lt : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
    have hdiv0 : lo.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hlo_lt
    simp only [hdiv0, Nat.add_zero]
    rw [Nat.add_comm (q.toNat * d.toNat) hi.toNat]
    rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hhi, Nat.zero_add]
  | succ k ih =>
    intro step hi lo d q hstep hk hd hhi hbound
    have hsne : (step == 0) = false := by
      apply beq_false_of_ne
      intro h0; subst h0; simp at hstep
    rw [div128Loop, hsne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hstep_sub : (step - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le step 1 (UInt64.le_iff_toNat_le.mpr (by have : (1 : UInt64).toNat = 1 := rfl; omega))]
      have : (1 : UInt64).toNat = 1 := rfl
      omega
    have hpow_ge : 2 ^ (k + 1) ≥ 2 := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have : 2 ^ k ≥ 1 := Nat.one_le_pow k 2 (by decide)
      omega
    have hq_lt63 : q.toNat < 2 ^ 63 := by
      have hmul : q.toNat * 2 ^ (k + 1) * d.toNat < 2 ^ 64 * d.toNat := by
        exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbound)
      have hq2k : q.toNat * 2 ^ (k + 1) < 2 ^ 64 := by
        exact Nat.lt_of_mul_lt_mul_right hmul
      have h2k : q.toNat * 2 ≤ q.toNat * 2 ^ (k + 1) := Nat.mul_le_mul_left _ hpow_ge
      omega
    let topBit := hi >>> 63
    let hi' := (hi <<< 1) ||| (lo >>> 63)
    let lo' := lo <<< 1
    let q' := q <<< 1
    let P := hi.toNat * 2 + lo.toNat / 2 ^ 63
    have hhi_lt64 : hi.toNat < 2 ^ 64 := hi.toBitVec.isLt
    have hlo_lt64 : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
    have hd_lt64 : d.toNat < 2 ^ 64 := d.toBitVec.isLt
    have hhi'_eq : hi'.toNat = (hi.toNat * 2) % 2 ^ 64 + lo.toNat / 2 ^ 63 := u64_shl1_or_shr63 hi lo
    have hlo'_eq : lo'.toNat = (lo.toNat * 2) % 2 ^ 64 := u64_shl1 lo
    have hq'_eq : q'.toNat = q.toNat * 2 := by
      dsimp only [q']; rw [u64_shl1, Nat.mod_eq_of_lt (by omega)]
    have htop : (topBit != 0) = true ↔ hi.toNat ≥ 2 ^ 63 := by
      dsimp only [topBit]
      rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj]
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [h0, u64_shr63]
      omega
    have hlo_decomp : lo.toNat / 2 ^ (64 - (k + 1)) =
        (lo.toNat / 2 ^ 63) * 2 ^ k + lo'.toNat / 2 ^ (64 - k) := by
      have hpow63 : (2 ^ 63 : Nat) = 2 ^ (64 - (k + 1)) * 2 ^ k := by
        rw [← Nat.pow_add]; congr 1; omega
      have hpow64 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := rfl
      have hpow_k1 : (2 ^ (64 - k) : Nat) = 2 * 2 ^ (64 - (k + 1)) := by
        have : 64 - k = (64 - (k + 1)) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hlo'_eq]
      have hmod2 : (lo.toNat * 2) % (2 * 2 ^ 63) = 2 * (lo.toNat % 2 ^ 63) := by
        rw [Nat.mul_comm lo.toNat 2, Nat.mul_mod_mul_left]
      rw [hpow64, hmod2, hpow_k1, Nat.mul_div_mul_left _ _ (by decide)]
      have hdiv_mod : lo.toNat = (lo.toNat / 2 ^ 63) * 2 ^ 63 + lo.toNat % 2 ^ 63 := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      calc lo.toNat / 2 ^ (64 - (k + 1))
          = ((lo.toNat / 2 ^ 63) * 2 ^ 63 + lo.toNat % 2 ^ 63) / 2 ^ (64 - (k + 1)) := by rw [← hdiv_mod]
        _ = ((lo.toNat / 2 ^ 63) * 2 ^ k * 2 ^ (64 - (k + 1)) + lo.toNat % 2 ^ 63) / 2 ^ (64 - (k + 1)) := by
            rw [hpow63, Nat.mul_assoc, Nat.mul_comm (2 ^ (64 - (k + 1))) (2 ^ k), ← Nat.mul_assoc]
        _ = (lo.toNat / 2 ^ 63) * 2 ^ k + (lo.toNat % 2 ^ 63) / 2 ^ (64 - (k + 1)) := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_comm]
    have hP_sum : P * 2 ^ k + lo'.toNat / 2 ^ (64 - k) =
        hi.toNat * 2 ^ (k + 1) + lo.toNat / 2 ^ (64 - (k + 1)) := by
      dsimp only [P]
      rw [hlo_decomp, Nat.add_mul]
      have h2k1 : hi.toNat * 2 * 2 ^ k = hi.toNat * 2 ^ (k + 1) := by
        rw [Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
      rw [h2k1]; omega
    by_cases hcond : (topBit != 0 || hi' >= d) = true
    · have hcond' : (hi >>> 63 != 0 || decide (hi <<< 1 ||| lo >>> 63 ≥ d)) = true := hcond
      simp only [hcond', ↓reduceIte]
      have hP_ge : P ≥ d.toNat := by
        rcases Bool.or_eq_true_iff.mp hcond with ht | hge
        · have := htop.mp ht; dsimp only [P]; omega
        · have hge' : d.toNat ≤ hi'.toNat := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hge)
          have : hi'.toNat ≤ P := by rw [hhi'_eq]; dsimp only [P]; omega
          omega
      have hhi_sub : (hi' - d).toNat = P - d.toNat := by
        have hP_lt : P < 2 * d.toNat := by dsimp only [P]; omega
        by_cases htop_b : hi.toNat ≥ 2 ^ 63
        · have hhi'_val : hi'.toNat + 2 ^ 64 = P := by
            rw [hhi'_eq]; dsimp only [P]; omega
          have hsub_wrap : (hi' - d).toNat = (hi'.toNat + 2 ^ 64 - d.toNat) % 2 ^ 64 := by
            rw [UInt64.toNat_sub]
            congr 1; omega
          rw [hsub_wrap, hhi'_val]
          exact Nat.mod_eq_of_lt (by omega)
        · have hhi'_val : hi'.toNat = P := by
            rw [hhi'_eq]; dsimp only [P]; omega
          rw [UInt64.toNat_sub_of_le hi' d (UInt64.le_iff_toNat_le.mpr (by omega)), hhi'_val]
      have hhi_next : (hi' - d).toNat < d.toNat := by rw [hhi_sub]; dsimp only [P]; omega
      have hq_next : (q' ||| 1).toNat = q.toNat * 2 + 1 := u64_shl1_or_one q hq_lt63
      have hval_eq : (q' ||| 1).toNat * 2 ^ k * d.toNat + (hi' - d).toNat * 2 ^ k + lo'.toNat / 2 ^ (64 - k) =
          q.toNat * 2 ^ (k + 1) * d.toNat + hi.toNat * 2 ^ (k + 1) + lo.toNat / 2 ^ (64 - (k + 1)) := by
        have h2k1 : (2 : Nat) ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        calc (q' ||| 1).toNat * 2 ^ k * d.toNat + (hi' - d).toNat * 2 ^ k + lo'.toNat / 2 ^ (64 - k)
            = (q.toNat * 2 + 1) * 2 ^ k * d.toNat + (P - d.toNat) * 2 ^ k + lo'.toNat / 2 ^ (64 - k) := by
                rw [hq_next, hhi_sub]
          _ = q.toNat * (2 * 2 ^ k) * d.toNat + P * 2 ^ k + lo'.toNat / 2 ^ (64 - k) := by
                have h1 : (q.toNat * 2 + 1) * 2 ^ k * d.toNat + (P - d.toNat) * 2 ^ k =
                    q.toNat * (2 * 2 ^ k) * d.toNat + P * 2 ^ k := by
                  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.sub_mul,
                    Nat.mul_assoc q.toNat 2 (2 ^ k), Nat.mul_comm (2 ^ k) d.toNat]
                  have hle : d.toNat * 2 ^ k ≤ P * 2 ^ k := Nat.mul_le_mul_right _ hP_ge
                  omega
                rw [h1]
          _ = q.toNat * 2 ^ (k + 1) * d.toNat + (P * 2 ^ k + lo'.toNat / 2 ^ (64 - k)) := by
                rw [← h2k1, Nat.add_assoc]
          _ = q.toNat * 2 ^ (k + 1) * d.toNat + hi.toNat * 2 ^ (k + 1) + lo.toNat / 2 ^ (64 - (k + 1)) := by
                rw [hP_sum, Nat.add_assoc]
      have hbound' : (q' ||| 1).toNat * 2 ^ k * d.toNat + (hi' - d).toNat * 2 ^ k + lo'.toNat / 2 ^ (64 - k) < 2 ^ 64 * d.toNat := by
        omega
      rw [ih (step - 1) (hi' - d) lo' d (q' ||| 1) hstep_sub (by omega) hd hhi_next hbound', hval_eq]
    · have hcond_f : (topBit != 0 || hi' >= d) = false := Bool.eq_false_iff.mpr hcond
      have hcond_f' : (hi >>> 63 != 0 || decide (hi <<< 1 ||| lo >>> 63 ≥ d)) = false := hcond_f
      simp only [hcond_f', Bool.false_eq_true, ↓reduceIte]
      have htop_f : (topBit != 0) = false := by
        cases ht : (topBit != 0)
        · rfl
        · simp [ht] at hcond_f
      have hhi_lt63 : ¬(hi.toNat ≥ 2 ^ 63) := fun h => by
        have := htop.mpr h; rw [this] at htop_f; cases htop_f
      have hhi'_val : hi'.toNat = P := by
        rw [hhi'_eq]; dsimp only [P]; omega
      have hhi_next : hi'.toNat < d.toNat := Nat.lt_of_not_le fun hnot => by
        have hle : d ≤ hi' := UInt64.le_iff_toNat_le.mpr hnot
        simp [hle] at hcond_f
      have hval_eq : q'.toNat * 2 ^ k * d.toNat + hi'.toNat * 2 ^ k + lo'.toNat / 2 ^ (64 - k) =
          q.toNat * 2 ^ (k + 1) * d.toNat + hi.toNat * 2 ^ (k + 1) + lo.toNat / 2 ^ (64 - (k + 1)) := by
        rw [hq'_eq, hhi'_val]
        have h2k1 : (2 : Nat) ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hqmul : q.toNat * 2 * 2 ^ k * d.toNat = q.toNat * 2 ^ (k + 1) * d.toNat := by
          rw [h2k1, Nat.mul_assoc q.toNat 2 (2 ^ k)]
        omega
      have hbound' : q'.toNat * 2 ^ k * d.toNat + hi'.toNat * 2 ^ k + lo'.toNat / 2 ^ (64 - k) < 2 ^ 64 * d.toNat := by
        omega
      rw [ih (step - 1) hi' lo' d q' hstep_sub (by omega) hd hhi_next hbound', hval_eq]

/-- Exactness of `div128Loop` for 64 iterations: when `hi < d` and `d > 0`,
    `div128Loop 64 hi lo d 0 = (hi * 2^64 + lo) / d`. -/
theorem div128Loop_spec (hi lo d : UInt64)
    (hd : d.toNat > 0) (hhi : hi.toNat < d.toNat) :
    (div128Loop 64 hi lo d 0).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat := by
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hlo : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
  have hbound : (0 : UInt64).toNat * 2 ^ 64 * d.toNat + hi.toNat * 2 ^ 64 + lo.toNat / 2 ^ (64 - 64) <
      2 ^ 64 * d.toNat := by
    rw [h0, Nat.sub_self, Nat.pow_zero, Nat.div_one]
    have hmul0 : 0 * 2 ^ 64 * d.toNat = 0 := by simp
    rw [hmul0, Nat.zero_add]
    have hle : (hi.toNat + 1) * 2 ^ 64 ≤ d.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hhi
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d.toNat (2 ^ 64)] at hle
    omega
  have hspec := div128Loop_spec_aux 64 64 hi lo d 0 h64 (Nat.le_refl 64) hd hhi hbound
  simpa [h0] using hspec

/-- Full exactness of `mulDiv64` across both the fast path (`hi == 0`) and the
    128-bit long-division path (`0 < hi < d`). -/
theorem mulDiv64_spec (a b d q : UInt64) (s s' : SvmState)
    (h : mulDiv64 a b d s = .ok q s') :
    s' = s ∧ d.toNat > 0 ∧ q.toNat = (a.toNat * b.toNat) / d.toNat := by
  have hex := mul128_exact a b
  unfold mulDiv64 at h
  simp only [Geppetto.require, SolanaM.require, Bind.bind, SolanaM.bind] at h
  by_cases hd : d > 0
  · have hdt : decide (d > 0) = true := decide_eq_true hd
    rw [hdt] at h
    simp only [↓reduceIte] at h
    have hd_pos : d.toNat > 0 := UInt64.lt_iff_toNat_lt.mp hd
    by_cases hhi0 : (mul128 a b).1 = 0
    · simp only [hhi0, beq_self_eq_true, ↓reduceIte, SolanaM.pure, Pure.pure] at h
      cases h
      refine ⟨rfl, hd_pos, ?_⟩
      rw [UInt64.toNat_div]
      have hlo : (mul128 a b).2.toNat = a.toNat * b.toNat := by
        rw [hhi0] at hex; simpa using hex
      rw [hlo]
    · have hbeq : ((mul128 a b).1 == 0) = false := beq_false_of_ne hhi0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : (mul128 a b).1 < d
      · have hltt : decide ((mul128 a b).1 < d) = true := decide_eq_true hlt
        rw [hltt] at h
        simp only [↓reduceIte, SolanaM.pure, Pure.pure] at h
        cases h
        refine ⟨rfl, hd_pos, ?_⟩
        rw [div128Loop_spec _ _ _ hd_pos (UInt64.lt_iff_toNat_lt.mp hlt), hex]
      · have hltf : decide ((mul128 a b).1 < d) = false := decide_eq_false hlt
        rw [hltf] at h; simp [SolanaM.pure, SolanaM.fail, SolanaM.bind] at h
  · have hdf : decide (d > 0) = false := decide_eq_false hd
    rw [hdf] at h; simp [SolanaM.fail] at h


/-- Checked 64-bit subtraction `a - b` (fails with `arithmeticOverflow` on underflow `a < b`). -/
@[inline] def checkedSub64 (a b : UInt64) : SolanaM UInt64 := do
  Geppetto.require (a >= b) ProgramError.arithmeticOverflow
  return a - b

/-- Checked 64-bit division `a / b` (fails with `arithmeticOverflow` on division by zero). -/
@[inline] def checkedDiv64 (a b : UInt64) : SolanaM UInt64 := do
  Geppetto.require (b > 0) ProgramError.arithmeticOverflow
  return a / b

theorem checkedSub64_spec (a b res : UInt64) (s s' : SvmState)
    (h : checkedSub64 a b s = .ok res s') :
    s' = s ∧ b ≤ a ∧ res.toNat = a.toNat - b.toNat := by
  unfold checkedSub64 Geppetto.require SolanaM.require at h
  simp only [Bind.bind, SolanaM.bind] at h
  by_cases hle : b ≤ a
  · have ht : decide (a ≥ b) = true := decide_eq_true hle
    rw [ht] at h
    simp only [↓reduceIte, SolanaM.pure, Pure.pure] at h
    cases h
    refine ⟨rfl, hle, ?_⟩
    exact UInt64.toNat_sub_of_le a b hle
  · have hf : decide (a ≥ b) = false := decide_eq_false hle
    rw [hf] at h; simp [SolanaM.fail] at h

theorem checkedDiv64_spec (a b res : UInt64) (s s' : SvmState)
    (h : checkedDiv64 a b s = .ok res s') :
    s' = s ∧ b.toNat > 0 ∧ res.toNat = a.toNat / b.toNat := by
  unfold checkedDiv64 Geppetto.require SolanaM.require at h
  simp only [Bind.bind, SolanaM.bind] at h
  by_cases hpos : b > 0
  · have ht : decide (b > 0) = true := decide_eq_true hpos
    rw [ht] at h
    simp only [↓reduceIte, SolanaM.pure, Pure.pure] at h
    cases h
    exact ⟨rfl, UInt64.lt_iff_toNat_lt.mp hpos, UInt64.toNat_div a b⟩
  · have hf : decide (b > 0) = false := decide_eq_false hpos
    rw [hf] at h; simp [SolanaM.fail] at h

def isqrt128Loop (bit ans hi lo : UInt64) : UInt64 :=
  if bit == 0 then ans
  else
    let cand := ans ||| bit
    let (pHi, pLo) := mul128 cand cand
    let nextAns := if pHi < hi || (pHi == hi && pLo <= lo) then cand else ans
    isqrt128Loop (bit >>> 1) nextAns hi lo
termination_by bit.toNat
decreasing_by
  have hpos : 0 < bit.toNat := Nat.pos_of_ne_zero fun h0 => by
    have : bit = 0 := by
      cases bit with | ofBitVec bv => congr 1; exact BitVec.eq_of_toNat_eq (by simpa using h0)
    simp_all
  rw [UInt64.toNat_shiftRight]
  have h1 : UInt64.toNat 1 % 64 = 1 := rfl
  rw [h1, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self hpos (by decide)

/-- Exact 128-bit integer square root `floor(sqrt(hi * 2^64 + lo))` (always fits in `UInt64`). -/
@[noinline] def isqrt128 (hi lo : UInt64) : UInt64 :=
  isqrt128Loop ((1 : UInt64) <<< 63) 0 hi lo

private theorem nat_lor_shift_add (m k : Nat) :
    (m * 2 ^ (k + 1)) ||| (2 ^ k) = m * 2 ^ (k + 1) + 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hL : (m * 2 ^ (k + 1)).testBit i = (decide (k + 1 ≤ i) && m.testBit (i - (k + 1))) := by
    rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  have hR : (2 ^ k).testBit i = decide (k = i) := Nat.testBit_two_pow
  have hSum : (m * 2 ^ (k + 1) + 2 ^ k).testBit i =
      (if i < k then false else if i = k then true else m.testBit (i - (k + 1))) := by
    have hpow : m * 2 ^ (k + 1) + 2 ^ k = (2 * m + 1) * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm m 2,
          Nat.add_mul, Nat.one_mul]
    rw [hpow, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases hlt : i < k
    · have : ¬(k ≤ i) := by omega
      simp [hlt, this]
    · by_cases heq : i = k
      · subst heq; simp [Nat.testBit_zero]
      · have hle : k ≤ i := by omega
        have hpos : i - k ≥ 1 := by omega
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        simp only [hlt, ↓reduceIte, heq, hle, decide_true, Bool.true_and]
        rw [hsub, Nat.testBit_succ]
        have : (2 * m + 1) / 2 = m := by omega
        rw [this]
  rw [hL, hR, hSum]
  by_cases hlt : i < k
  · have h1 : ¬(k + 1 ≤ i) := by omega
    have h2 : k ≠ i := by omega
    simp [hlt, h1, h2]
  · by_cases heq : i = k
    · subst heq; simp
    · have h1 : k + 1 ≤ i := by omega
      have h2 : k ≠ i := by omega
      simp [hlt, heq, h1, h2]

private theorem isqrt128Loop_spec (b : Nat) (hb : b ≤ 64) (bit ans hi lo : UInt64)
    (hbit : bit = if b = 0 then 0 else (1 : UInt64) <<< (UInt64.ofNat (b - 1)))
    (hmod : ans.toNat % 2 ^ b = 0)
    (hlo_sq : ans.toNat ^ 2 ≤ hi.toNat * 2 ^ 64 + lo.toNat)
    (hhi_sq : hi.toNat * 2 ^ 64 + lo.toNat < (ans.toNat + 2 ^ b) ^ 2) :
    let q := isqrt128Loop bit ans hi lo
    q.toNat ^ 2 ≤ hi.toNat * 2 ^ 64 + lo.toNat ∧
    hi.toNat * 2 ^ 64 + lo.toNat < (q.toNat + 1) ^ 2 := by
  induction b generalizing bit ans with
  | zero =>
    subst hbit
    simp only [↓reduceIte]
    rw [isqrt128Loop]
    simp only [beq_self_eq_true, ↓reduceIte]
    simpa using ⟨hlo_sq, hhi_sq⟩
  | succ k ih =>
    have hk : k ≤ 63 := by omega
    have hk64 : k < 64 := by omega
    have hbit_eq : bit = (1 : UInt64) <<< (UInt64.ofNat k) := by
      simpa [Nat.succ_sub_one] using hbit
    have hbit_toNat : bit.toNat = 2 ^ k := by
      rw [hbit_eq, UInt64.toNat_shiftLeft]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hmodk : (UInt64.ofNat k).toNat % 64 = k := by
        have hlt : k < 2 ^ 64 := by omega
        have htoNat : (UInt64.ofNat k).toNat = k := by simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
        rw [htoNat]
        exact Nat.mod_eq_of_lt hk64
      rw [h1, hmodk, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk64)
    have hbit_ne : bit ≠ 0 := by
      intro h0
      rw [h0] at hbit_toNat
      have hz : (0 : UInt64).toNat = 0 := rfl
      rw [hz] at hbit_toNat
      have : 0 < 2 ^ k := Nat.pow_pos (by decide)
      omega
    have hshr : (bit >>> 1) = if k = 0 then 0 else (1 : UInt64) <<< (UInt64.ofNat (k - 1)) := by
      have hu64 : ∀ a b : UInt64, a.toNat = b.toNat → a = b := fun a b h => by
        cases a with | ofBitVec _ => cases b with | ofBitVec _ => congr 1; exact BitVec.eq_of_toNat_eq h
      apply hu64
      rw [UInt64.toNat_shiftRight]
      have h1 : (1 : UInt64).toNat % 64 = 1 := rfl
      rw [h1, Nat.shiftRight_eq_div_pow, hbit_toNat]
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · simp only [hk0, ↓reduceIte]
        rw [UInt64.toNat_shiftLeft]
        have h1' : (1 : UInt64).toNat = 1 := rfl
        have hk1 : k - 1 < 64 := by omega
        have hmodk1 : (UInt64.ofNat (k - 1)).toNat % 64 = k - 1 := by
          have hlt : k - 1 < 2 ^ 64 := by omega
          have htoNat : (UInt64.ofNat (k - 1)).toNat = k - 1 := by simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
          rw [htoNat]
          exact Nat.mod_eq_of_lt hk1
        rw [h1', hmodk1, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk1)]
        have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
          rw [← Nat.pow_succ, show (k - 1).succ = k by omega]
        rw [hpow, show (2 : Nat) ^ 1 = 2 by rfl, Nat.mul_div_cancel _ (by decide)]
    have hcand_toNat : (ans ||| bit).toNat = ans.toNat + 2 ^ k := by
      rw [UInt64.toNat_or, hbit_toNat]
      have hd : ans.toNat = (ans.toNat / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
        have := Nat.div_add_mod ans.toNat (2 ^ (k + 1))
        rw [hmod, Nat.add_zero, Nat.mul_comm] at this
        exact this.symm
      rw [hd]
      exact nat_lor_shift_add (ans.toNat / 2 ^ (k + 1)) k
    have hmul := mul128_exact (ans ||| bit) (ans ||| bit)
    let prod := mul128 (ans ||| bit) (ans ||| bit)
    have hprod_eq : prod.1.toNat * 2 ^ 64 + prod.2.toNat = (ans.toNat + 2 ^ k) ^ 2 := by
      rw [← hcand_toNat, Nat.pow_two]
      exact hmul
    have hcond_iff : (prod.1 < hi || (prod.1 == hi && prod.2 <= lo)) = true ↔
        (ans.toNat + 2 ^ k) ^ 2 ≤ hi.toNat * 2 ^ 64 + lo.toNat := by
      rw [← hprod_eq]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h
        rcases h with hlt | ⟨heq, hle⟩
        · have hlt' : prod.1.toNat < hi.toNat := UInt64.lt_iff_toNat_lt.mp hlt
          have hmul_le : (prod.1.toNat + 1) * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 :=
            Nat.mul_le_mul_right (2 ^ 64) hlt'
          have hp2 : prod.2.toNat < 2 ^ 64 := prod.2.toBitVec.isLt
          have hsum : prod.1.toNat * 2 ^ 64 + prod.2.toNat < (prod.1.toNat + 1) * 2 ^ 64 := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hp2 _
          have hlo0 : hi.toNat * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 + lo.toNat := Nat.le_add_right _ _
          exact Nat.le_of_lt (Nat.lt_of_lt_of_le hsum (Nat.le_trans hmul_le hlo0))
        · subst heq
          have hle' : prod.2.toNat ≤ lo.toNat := UInt64.le_iff_toNat_le.mp hle
          exact Nat.add_le_add_left hle' _
      · intro h
        by_cases hlt : prod.1 < hi
        · exact Or.inl hlt
        · have hge : hi.toNat ≤ prod.1.toNat := by
            have := UInt64.not_lt.mp hlt
            exact UInt64.le_iff_toNat_le.mp this
          have hlo2 : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
          have heq : prod.1.toNat = hi.toNat := by
            rcases Nat.lt_or_eq_of_le hge with hgt | heq
            · exfalso
              have hmul_le : (hi.toNat + 1) * 2 ^ 64 ≤ prod.1.toNat * 2 ^ 64 :=
                Nat.mul_le_mul_right (2 ^ 64) hgt
              have hsum : hi.toNat * 2 ^ 64 + lo.toNat < (hi.toNat + 1) * 2 ^ 64 := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hlo2 _
              have hp0 : prod.1.toNat * 2 ^ 64 ≤ prod.1.toNat * 2 ^ 64 + prod.2.toNat :=
                Nat.le_add_right _ _
              exact absurd (Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le hsum (Nat.le_trans hmul_le hp0))) (Nat.lt_irrefl _)
            · exact heq.symm
          have heq' : prod.1 = hi := by
            cases h1 : prod.1 with | ofBitVec _ => cases h2 : hi with | ofBitVec _ =>
              congr 1; apply BitVec.eq_of_toNat_eq; simpa [h1, h2] using heq
          right
          refine ⟨heq', ?_⟩
          rw [heq] at h
          exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_add_le_add_left h)
    rw [isqrt128Loop]
    have hbf : (bit == 0) = false := beq_false_of_ne hbit_ne
    rw [hbf]
    by_cases hle : (ans.toNat + 2 ^ k) ^ 2 ≤ hi.toNat * 2 ^ 64 + lo.toNat
    · have hc : (prod.1 < hi || (prod.1 == hi && prod.2 <= lo)) = true := hcond_iff.mpr hle
      change isqrt128Loop (bit >>> 1)
          (if prod.1 < hi || (prod.1 == hi && prod.2 <= lo) then ans ||| bit else ans)
          hi lo |> fun q =>
          q.toNat ^ 2 ≤ hi.toNat * 2 ^ 64 + lo.toNat ∧
          hi.toNat * 2 ^ 64 + lo.toNat < (q.toNat + 1) ^ 2
      rw [hc]
      simp only [↓reduceIte]
      apply ih (by omega) (bit >>> 1) (ans ||| bit) hshr
      · rw [hcand_toNat]
        have hmodk : ans.toNat % 2 ^ k = 0 := by
          have : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, by rw [Nat.pow_succ]⟩
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_of_mod_eq_zero hmod))
        rw [Nat.add_mod, hmodk, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
      · rw [hcand_toNat]; exact hle
      · rw [hcand_toNat]
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        rw [hpow, ← Nat.add_assoc] at hhi_sq
        exact hhi_sq
    · have hc : (prod.1 < hi || (prod.1 == hi && prod.2 <= lo)) = false := by
        cases h : (prod.1 < hi || (prod.1 == hi && prod.2 <= lo))
        · rfl
        · exact absurd (hcond_iff.mp h) hle
      change isqrt128Loop (bit >>> 1)
          (if prod.1 < hi || (prod.1 == hi && prod.2 <= lo) then ans ||| bit else ans)
          hi lo |> fun q =>
          q.toNat ^ 2 ≤ hi.toNat * 2 ^ 64 + lo.toNat ∧
          hi.toNat * 2 ^ 64 + lo.toNat < (q.toNat + 1) ^ 2
      rw [hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih (by omega) (bit >>> 1) ans hshr
      · have : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, by rw [Nat.pow_succ]⟩
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_of_mod_eq_zero hmod))
      · exact hlo_sq
      · omega

/-- Exact correctness of `isqrt128`: `q = floor(sqrt(hi * 2^64 + lo))` for all 128-bit inputs. -/
theorem isqrt128_spec (hi lo : UInt64) :
    let q := isqrt128 hi lo
    q.toNat ^ 2 ≤ hi.toNat * 2 ^ 64 + lo.toNat ∧
    hi.toNat * 2 ^ 64 + lo.toNat < (q.toNat + 1) ^ 2 := by
  unfold isqrt128
  apply isqrt128Loop_spec 64 (by decide) ((1 : UInt64) <<< 63) 0 hi lo
  · rfl
  · simp
  · simp
  · have hhi : hi.toNat < 2 ^ 64 := hi.toBitVec.isLt
    have hlo : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
    simp only [UInt64.toNat_zero, Nat.zero_add]
    have hle : (hi.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 :=
      Nat.mul_le_mul_right (2 ^ 64) hhi
    have hsum : hi.toNat * 2 ^ 64 + lo.toNat < (hi.toNat + 1) * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow64 : (2 : Nat) ^ 64 * 2 ^ 64 = (2 ^ 64) ^ 2 := (Nat.pow_two _).symm
    exact hpow64 ▸ Nat.lt_of_lt_of_le hsum hle

end Geppetto.Math

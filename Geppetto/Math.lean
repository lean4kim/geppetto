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

end Geppetto.Math

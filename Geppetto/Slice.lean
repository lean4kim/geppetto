/-
  Geppetto.Slice
  Zero-copy little-endian readers and writers over raw SVM pointers (`ByteSlice` / `Ptr`).
  No heap allocation, no intermediate structs — every load/store compiles to a single sBPF op.
-/
import LeanSVM
import Geppetto.Error

namespace Geppetto.Slice

open LeanSVM

/-- Read a `UInt8` at `base + off`, failing with `err` if `off >= len`. -/
@[inline] def readU8 (base len off : UInt64) (err : UInt64 := ProgramError.invalidInstructionData) :
    SolanaM (UInt8 × UInt64) := do
  SolanaM.require (off < len) err
  let v ← rawLoadU8 (base + off)
  return (v, off + 1)

/-- Read a little-endian `UInt16` at `base + off`, failing with `err` if `off + 2 > len`. -/
@[inline] def readU16 (base len off : UInt64) (err : UInt64 := ProgramError.invalidInstructionData) :
    SolanaM (UInt16 × UInt64) := do
  SolanaM.require (off + 2 <= len && off <= off + 2) err
  let v ← rawLoadU16 (base + off)
  return (v, off + 2)

/-- Read a little-endian `UInt32` at `base + off`, failing with `err` if `off + 4 > len`. -/
@[inline] def readU32 (base len off : UInt64) (err : UInt64 := ProgramError.invalidInstructionData) :
    SolanaM (UInt32 × UInt64) := do
  SolanaM.require (off + 4 <= len && off <= off + 4) err
  let v ← rawLoadU32 (base + off)
  return (v, off + 4)

/-- Read a little-endian `UInt64` at `base + off`, failing with `err` if `off + 8 > len`. -/
@[inline] def readU64 (base len off : UInt64) (err : UInt64 := ProgramError.invalidInstructionData) :
    SolanaM (UInt64 × UInt64) := do
  SolanaM.require (off + 8 <= len && off <= off + 8) err
  let v ← rawLoadU64 (base + off)
  return (v, off + 8)

/-- Return a zero-copy pointer to a 32-byte Pubkey at `base + off`, failing with `err` if `off + 32 > len`. -/
@[inline] def readPubkeyPtr (base len off : UInt64) (err : UInt64 := ProgramError.invalidInstructionData) :
    SolanaM (Ptr × UInt64) := do
  SolanaM.require (off + 32 <= len && off <= off + 32) err
  return (base + off, off + 32)

/-- Copy `n` bytes from `src` to `dst` forward (safe when `dst ≤ src` or non-overlapping). -/
@[noinline] def copyBytes (dst src n i : UInt64) : SolanaM Unit := do
  if h : i < n then
    let b ← rawLoadU8 (src + i)
    rawStoreU8 (dst + i) b
    copyBytes dst src n (i + 1)
  else
    return ()
termination_by n.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : n.toNat < UInt64.size := n.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Zero `n` bytes starting at `dst` from index `i` using 8-byte `u64` stores + byte tail. -/
@[noinline] def zeroBytes (dst n i : UInt64) : SolanaM Unit := do
  if h8 : i + 8 <= n && i < i + 8 then
    rawStoreU64 (dst + i) 0
    zeroBytes dst n (i + 8)
  else if h1 : i < n then
    rawStoreU8 (dst + i) 0
    zeroBytes dst n (i + 1)
  else
    return ()
termination_by n.toNat - i.toNat
decreasing_by
  · have hle : (i + 8).toNat ≤ n.toNat := by
      have h' : i + 8 ≤ n := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h8; exact h8.1
      exact UInt64.le_iff_toNat_le.mp h'
    have hlt : i.toNat < (i + 8).toNat := by
      have h' : i < i + 8 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h8; exact h8.2
      exact UInt64.lt_iff_toNat_lt.mp h'
    omega
  · have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h1
    have h1v : (1 : UInt64).toNat = 1 := rfl
    have hsz : n.toNat < UInt64.size := n.toBitVec.isLt
    have hszVal : UInt64.size = 18446744073709551616 := rfl
    have hadd : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, h1v, Nat.mod_eq_of_lt (by omega)]
    omega

end Geppetto.Slice

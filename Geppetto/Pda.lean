/-
  Geppetto.Pda
  Zero-heap SHA-256 PDA derivation and verification (`ProgramDerivedAddress`).
-/
import LeanSVM
import Geppetto.Error

namespace Geppetto.Pda

open LeanSVM

/-- Write `"ProgramDerivedAddress"` (21 bytes) at `ptr`. -/
@[inline] def writePdaMarker (ptr : Ptr) : SolanaM Unit := do
  rawStoreU64 ptr        0x446d6172676f7250 -- "ProgramD"
  rawStoreU64 (ptr + 8)  0x6441646576697265 -- "erivedAd"
  rawStoreU32 (ptr + 16) 0x73657264         -- "dres"
  rawStoreU8  (ptr + 20) 0x73               -- "s"

/-- Write a `(ptr, len)` `SolBytes` slice entry at `arrPtr + idx * 16`. -/
@[inline] def writeShaSlice (arrPtr : Ptr) (idx : UInt64) (sPtr sLen : UInt64) : SolanaM Unit := do
  let off := idx * 16
  rawStoreU64 (arrPtr + off) sPtr
  rawStoreU64 (arrPtr + off + 8) sLen

/-- Verify a 2-seed + bump PDA: `seeds = [s0, s1, [bump]]`.
    Computes `SHA256(s0 || s1 || [bump] || progId || "ProgramDerivedAddress")`
    and checks equality with `expectedKeyPtr`. -/
@[noinline] def requirePda2
    (expectedKeyPtr progIdPtr s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← rawStackAlloc 144
  -- [0]: bump, [1..22]: marker, [32..64]: outPtr, [64..144]: 5 slices * 16B = 80B
  rawStoreU8 buf bump
  writePdaMarker (buf + 1)
  let outPtr := buf + 32
  let slices := buf + 64
  writeShaSlice slices 0 s0Ptr s0Len
  writeShaSlice slices 1 s1Ptr s1Len
  writeShaSlice slices 2 buf 1
  writeShaSlice slices 3 progIdPtr 32
  writeShaSlice slices 4 (buf + 1) 21
  let rc ← sha256 slices 5 outPtr
  SolanaM.require (rc == 0) ProgramError.invalidSeeds
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq ProgramError.invalidSeeds

/-- Verify a 3-seed + bump PDA: `seeds = [s0, s1, s2, [bump]]`. -/
@[noinline] def requirePda3
    (expectedKeyPtr progIdPtr s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64)
    (s2Ptr : Ptr) (s2Len : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← rawStackAlloc 160
  -- [0]: bump, [1..22]: marker, [32..64]: outPtr, [64..160]: 6 slices * 16B = 96B
  rawStoreU8 buf bump
  writePdaMarker (buf + 1)
  let outPtr := buf + 32
  let slices := buf + 64
  writeShaSlice slices 0 s0Ptr s0Len
  writeShaSlice slices 1 s1Ptr s1Len
  writeShaSlice slices 2 s2Ptr s2Len
  writeShaSlice slices 3 buf 1
  writeShaSlice slices 4 progIdPtr 32
  writeShaSlice slices 5 (buf + 1) 21
  let rc ← sha256 slices 6 outPtr
  SolanaM.require (rc == 0) ProgramError.invalidSeeds
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq ProgramError.invalidSeeds

end Geppetto.Pda

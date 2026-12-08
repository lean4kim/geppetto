/-
  Geppetto.Pda
  Zero-heap native Solana PDA derivation and verification (`sol_create_program_address`
  and `sol_try_find_program_address`).
-/
import LeanSVM
import Geppetto.Error

namespace Geppetto.Pda

open LeanSVM

/-- Write a `(ptr, len)` `SolBytes` seed slice entry at `arrPtr + idx * 16`. -/
@[inline] def writeSeedSlice (arrPtr : Ptr) (idx : UInt64) (sPtr sLen : UInt64) : SolanaM Unit := do
  let off := idx * 16
  rawStoreU64 (arrPtr + off) sPtr
  rawStoreU64 (arrPtr + off + 8) sLen

/-- Verify a 1-seed + bump PDA: `seeds = [s0, [bump]]` via `sol_create_program_address`. -/
@[noinline] def requirePda1
    (expectedKeyPtr progIdPtr s0Ptr : Ptr) (s0Len : UInt64) (bump : UInt8) : SolanaM Unit := do
  -- [0]: bump, [8..40]: outPtr (32B), [40..72]: 2 seed slices * 16B = 32B
  let buf ← rawStackAlloc 72
  rawStoreU8 buf bump
  let outPtr := buf + 8
  let slices := buf + 40
  writeSeedSlice slices 0 s0Ptr s0Len
  writeSeedSlice slices 1 buf 1
  let rc ← createProgramAddress slices 2 progIdPtr outPtr
  SolanaM.require (rc == 0) ProgramError.invalidSeeds
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq ProgramError.invalidSeeds

/-- Verify a 2-seed + bump PDA: `seeds = [s0, s1, [bump]]` via `sol_create_program_address`
    (enforces Agave off-curve Ed25519 validation and checks equality with `expectedKeyPtr`). -/
@[noinline] def requirePda2
    (expectedKeyPtr progIdPtr s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64) (bump : UInt8) : SolanaM Unit := do
  -- [0]: bump, [8..40]: outPtr (32B), [40..88]: 3 seed slices * 16B = 48B
  let buf ← rawStackAlloc 88
  rawStoreU8 buf bump
  let outPtr := buf + 8
  let slices := buf + 40
  writeSeedSlice slices 0 s0Ptr s0Len
  writeSeedSlice slices 1 s1Ptr s1Len
  writeSeedSlice slices 2 buf 1
  let rc ← createProgramAddress slices 3 progIdPtr outPtr
  SolanaM.require (rc == 0) ProgramError.invalidSeeds
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq ProgramError.invalidSeeds

/-- Verify a 3-seed + bump PDA: `seeds = [s0, s1, s2, [bump]]` via `sol_create_program_address`. -/
@[noinline] def requirePda3
    (expectedKeyPtr progIdPtr s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64)
    (s2Ptr : Ptr) (s2Len : UInt64) (bump : UInt8) : SolanaM Unit := do
  -- [0]: bump, [8..40]: outPtr (32B), [40..104]: 4 seed slices * 16B = 64B
  let buf ← rawStackAlloc 104
  rawStoreU8 buf bump
  let outPtr := buf + 8
  let slices := buf + 40
  writeSeedSlice slices 0 s0Ptr s0Len
  writeSeedSlice slices 1 s1Ptr s1Len
  writeSeedSlice slices 2 s2Ptr s2Len
  writeSeedSlice slices 3 buf 1
  let rc ← createProgramAddress slices 4 progIdPtr outPtr
  SolanaM.require (rc == 0) ProgramError.invalidSeeds
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq ProgramError.invalidSeeds

/-- Derive the canonical 2-seed PDA into `outKeyPtr` via `sol_try_find_program_address`
    and return the canonical bump seed. -/
@[noinline] def findPda2
    (progIdPtr s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64) (outKeyPtr : Ptr) : SolanaM UInt8 := do
  -- [0]: bumpOut, [8..40]: 2 seed slices * 16B = 32B
  let buf ← rawStackAlloc 40
  let slices := buf + 8
  writeSeedSlice slices 0 s0Ptr s0Len
  writeSeedSlice slices 1 s1Ptr s1Len
  let rc ← tryFindProgramAddress slices 2 progIdPtr outKeyPtr buf
  SolanaM.require (rc == 0) ProgramError.invalidSeeds
  rawLoadU8 buf

/-- Derive the canonical 3-seed PDA into `outKeyPtr` via `sol_try_find_program_address`
    and return the canonical bump seed. -/
@[noinline] def findPda3
    (progIdPtr s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64)
    (s2Ptr : Ptr) (s2Len : UInt64) (outKeyPtr : Ptr) : SolanaM UInt8 := do
  -- [0]: bumpOut, [8..56]: 3 seed slices * 16B = 48B
  let buf ← rawStackAlloc 56
  let slices := buf + 8
  writeSeedSlice slices 0 s0Ptr s0Len
  writeSeedSlice slices 1 s1Ptr s1Len
  writeSeedSlice slices 2 s2Ptr s2Len
  let rc ← tryFindProgramAddress slices 3 progIdPtr outKeyPtr buf
  SolanaM.require (rc == 0) ProgramError.invalidSeeds
  rawLoadU8 buf

/-- Verify that `expectedKeyPtr` is the canonical 2-seed PDA for `progIdPtr` and return its canonical bump. -/
@[noinline] def requireCanonicalPda2
    (expectedKeyPtr progIdPtr s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64) : SolanaM UInt8 := do
  let outPtr ← rawStackAlloc 32
  let bump ← findPda2 progIdPtr s0Ptr s0Len s1Ptr s1Len outPtr
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq ProgramError.invalidSeeds
  return bump

/-- Verify that `expectedKeyPtr` is the canonical 3-seed PDA for `progIdPtr` and return its canonical bump. -/
@[noinline] def requireCanonicalPda3
    (expectedKeyPtr progIdPtr s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64)
    (s2Ptr : Ptr) (s2Len : UInt64) : SolanaM UInt8 := do
  let outPtr ← rawStackAlloc 32
  let bump ← findPda3 progIdPtr s0Ptr s0Len s1Ptr s1Len s2Ptr s2Len outPtr
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq ProgramError.invalidSeeds
  return bump

end Geppetto.Pda

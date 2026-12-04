/-
  Geppetto.Entrypoint
  Pinocchio-style zero-copy entrypoint helpers:
  - Demand-driven / lazy account parsing (`parse0`, `lazyHeader`)
  - 1-byte tag and 8-byte discriminator readers
-/
import LeanSVM
import Geppetto.Error
import Geppetto.Slice

namespace Geppetto.Entrypoint

open LeanSVM

/-- Read 1-byte instruction discriminator and return `(tag, payloadPtr, payloadLen)`. -/
@[inline] def splitTag1 (ixPtr ixLen : UInt64) : SolanaM (UInt8 × Ptr × UInt64) := do
  SolanaM.require (ixLen >= 1) ProgramError.invalidInstructionData
  let tag ← rawLoadU8 ixPtr
  return (tag, ixPtr + 1, ixLen - 1)

/-- Read 8-byte instruction discriminator (`UInt64` LE) and return `(disc, payloadPtr, payloadLen)`. -/
@[inline] def splitTag8 (ixPtr ixLen : UInt64) : SolanaM (UInt64 × Ptr × UInt64) := do
  SolanaM.require (ixLen >= 8) ProgramError.invalidInstructionData
  let disc ← rawLoadU64 ixPtr
  return (disc, ixPtr + 8, ixLen - 8)

/-- Read instruction data `(ixPtr, ixLen, progIdPtr)` without parsing any accounts (lazy entrypoint). -/
@[inline] def lazyHeader (input : Ptr) : SolanaM (UInt64 × Ptr × Ptr × UInt64 × Ptr) := do
  let numAccs ← Input.numAccounts input
  let cursor := Input.firstAccount input
  let (ixSlice, progIdPtr) ← Input.parse0 input
  return (numAccs, cursor, ixSlice.ptr, ixSlice.len, progIdPtr)

end Geppetto.Entrypoint

/-
  Geppetto.Cpi
  Pinocchio-style zero-heap CPI primitives (`invoke`, `invokeSigned`, `SolSignerSeedsC`).
-/
import LeanSVM
import Geppetto.Error

namespace Geppetto.Cpi

open LeanSVM
open LeanSVM.CPI

abbrev SIGNER_SEEDS_2_SIZE : UInt64 := 56

/-- Write a 2-seed `SolSignerSeedsC` (`[s0, [bump]]`) into a 56-byte `sbuf`
    (`seedBuf:8 + seedsArr:32 + signersArr:16` = 56B). Returns `signersArr`. -/
@[inline] def writeSignerSeeds2 (sbuf : Ptr) (s0Ptr : Ptr) (s0Len : UInt64) (bump : UInt8) :
    SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 40
  storeU8  sbuf 0 bump
  storeU64 seedsArr 0  s0Ptr
  storeU64 seedsArr 8  s0Len
  storeU64 seedsArr 16 sbuf
  storeU64 seedsArr 24 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 2
  return signersArr

/-- Write a 3-seed `SolSignerSeedsC` (`[s0, s1, [bump]]`) into a 72-byte `sbuf`
    (`seedBuf:8 + seedsArr:48 + signersArr:16`). Returns `signersArr`. -/
@[inline] def writeSignerSeeds3 (sbuf : Ptr) (s0Ptr : Ptr) (s0Len : UInt64)
    (s1Ptr : Ptr) (s1Len : UInt64) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU8  sbuf 0 bump
  storeU64 seedsArr 0  s0Ptr
  storeU64 seedsArr 8  s0Len
  storeU64 seedsArr 16 s1Ptr
  storeU64 seedsArr 24 s1Len
  storeU64 seedsArr 32 sbuf
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- Invoke a CPI instruction without PDA signers. -/
@[inline] def invoke (ixPtr infosPtr infosLen : UInt64) : SolanaM Unit := do
  let rc ← sysInvokeSignedC ixPtr infosPtr infosLen 0 0
  SolanaM.require (rc == 0) rc

/-- Invoke a CPI instruction with `signersLen` PDA signers at `signersPtr`. -/
@[inline] def invokeSigned (ixPtr infosPtr infosLen signersPtr signersLen : UInt64) :
    SolanaM Unit := do
  let rc ← sysInvokeSignedC ixPtr infosPtr infosLen signersPtr signersLen
  SolanaM.require (rc == 0) rc

end Geppetto.Cpi

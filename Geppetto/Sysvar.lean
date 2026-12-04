/-
  Geppetto.Sysvar
  Pinocchio-style zero-heap Solana Sysvar readers (`Clock`).
-/
import LeanSVM
import Geppetto.Error

namespace Geppetto.Sysvar

open LeanSVM

namespace Clock

/-- Read `Clock.slot` (`UInt64` at byte offset `0` of `sol_get_clock_sysvar`). -/
@[noinline] def slot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) ProgramError.unsupportedSysvar
  rawLoadU64 buf

/-- Read `Clock.unix_timestamp` (`Int64`/`UInt64` at byte offset `32` of `sol_get_clock_sysvar`). -/
@[noinline] def unixTimestamp : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) ProgramError.unsupportedSysvar
  rawLoadU64 (buf + 32)

end Clock

end Geppetto.Sysvar

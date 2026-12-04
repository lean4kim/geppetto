/-
  Geppetto.Log
  Pinocchio-style (`pinocchio-log`) zero-heap logging and return-data helpers.
-/
import LeanSVM

namespace Geppetto.Log

open LeanSVM

/-- Log a compile-time string message (`sol_log_`). -/
@[inline] def msg (s : String) : SolanaM Unit :=
  sysLog s

/-- Log 5 `UInt64` values (`sol_log_64_`). -/
@[inline] def log64 (a b c d e : UInt64) : SolanaM Unit :=
  sysLog64 a b c d e

/-- Log remaining compute units (`sol_log_compute_units_`). -/
@[inline] def computeUnits : SolanaM Unit :=
  sysLogComputeUnits

/-- Set program return data (`sol_set_return_data`). -/
@[inline] def setReturnData (bytesPtr len : UInt64) : SolanaM Unit :=
  sysSetReturnData bytesPtr len

end Geppetto.Log

/-
  Geppetto.Log
  Pinocchio-style (`pinocchio-log`) zero-heap logging and return-data helpers.
-/
import LeanSVM
import Geppetto.Error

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

/-- Read program return data (`sol_get_return_data`), returning the actual return-data length. -/
@[inline] def getReturnData (dataOutPtr maxLen programIdOutPtr : UInt64) : SolanaM UInt64 :=
  LeanSVM.getReturnData dataOutPtr maxLen programIdOutPtr

/-- Probe the current return-data byte length without copying (`sol_get_return_data(0, 0, 0)`). -/
@[inline] def returnDataLen : SolanaM UInt64 :=
  LeanSVM.getReturnData 0 0 0

/-- Read program return data into `dataOutPtr` (up to `maxLen` bytes) and verify that the
    returning program ID matches `expectedProgIdPtr`. Returns actual return-data length. -/
@[noinline] def getReturnDataChecked (expectedProgIdPtr dataOutPtr maxLen : UInt64) :
    SolanaM UInt64 := do
  let progOut ← rawStackAlloc 32
  let actualLen ← LeanSVM.getReturnData dataOutPtr maxLen progOut
  SolanaM.require (actualLen > 0) ProgramError.invalidAccountData
  let ok ← pubkeyEq expectedProgIdPtr progOut
  SolanaM.require ok ProgramError.incorrectProgramId
  return actualLen

end Geppetto.Log

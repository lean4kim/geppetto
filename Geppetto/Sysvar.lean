/-
  Geppetto.Sysvar
  Pinocchio-style zero-heap Solana Sysvar readers (`Clock`, `Rent`).
-/
import LeanSVM
import Geppetto.Error
import Geppetto.Math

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

namespace Rent

/-- Read `Rent.lamports_per_byte_year` (`UInt64` at offset `0` of `sol_get_rent_sysvar`). -/
@[noinline] def lamportsPerByteYear : SolanaM UInt64 := do
  let buf ← stackAlloc 24
  let rc ← getRent buf
  SolanaM.require (rc == 0) ProgramError.unsupportedSysvar
  rawLoadU64 buf

/-- Read `Rent.exemption_threshold` as raw IEEE-754 `f64` bits (offset `8`). -/
@[noinline] def exemptionThresholdBits : SolanaM UInt64 := do
  let buf ← stackAlloc 24
  let rc ← getRent buf
  SolanaM.require (rc == 0) ProgramError.unsupportedSysvar
  rawLoadU64 (buf + 8)

/-- Compute the live rent-exempt minimum balance for `space` bytes using `sol_get_rent_sysvar`
    (`floor((space + 128) * lamports_per_byte_year * exemption_threshold)`). -/
@[noinline] def minimumBalance (space : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 24
  let rc ← getRent buf
  SolanaM.require (rc == 0) ProgramError.unsupportedSysvar
  let lpby ← rawLoadU64 buf
  let threshBits ← rawLoadU64 (buf + 8)
  let totalBytes ← checkedAdd64 space 128
  let annual ← checkedMul64 totalBytes lpby
  if threshBits == 0x4000000000000000 then
    checkedMul64 annual 2
  else if threshBits == 0x3ff0000000000000 then
    return annual
  else do
    -- General positive finite IEEE-754 f64 decode: mant * 2^(exp - 52)
    Geppetto.require ((threshBits >>> 63) == 0) ProgramError.unsupportedSysvar
    let expBits := (threshBits >>> 52) &&& 0x7ff
    Geppetto.require (expBits > 0 && expBits < 0x7ff) ProgramError.unsupportedSysvar
    let mant := ((1 : UInt64) <<< 52) ||| (threshBits &&& 0x000fffffffffffff)
    let denomShift : UInt64 := 52
    if expBits >= 1023 then do
      let shift := expBits - 1023
      Geppetto.require (shift < 12) ProgramError.arithmeticOverflow
      let scaled := mant <<< shift
      Geppetto.Math.mulDiv64 annual scaled ((1 : UInt64) <<< denomShift)
    else do
      let shift := 1023 - expBits
      Geppetto.require (shift < 12) ProgramError.arithmeticOverflow
      let scaled ← Geppetto.Math.mulDiv64 annual mant ((1 : UInt64) <<< denomShift)
      return scaled >>> shift

end Rent

end Geppetto.Sysvar

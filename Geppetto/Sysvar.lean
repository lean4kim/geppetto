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

@[inline] private def requireSysvarKey (acc : AccountView)
    (w0 w1 w2 w3 : UInt64) : SolanaM Unit := do
  let k := LeanSVM.AccountView.keyPtr acc
  let a0 ← rawLoadU64 k
  let a1 ← rawLoadU64 (k + 8)
  let a2 ← rawLoadU64 (k + 16)
  let a3 ← rawLoadU64 (k + 24)
  SolanaM.require (a0 == w0 && a1 == w1 && a2 == w2 && a3 == w3)
    ProgramError.invalidArgument

/- Zero-copy reader for the `EpochSchedule` sysvar account
   (`SysvarEpochSched111111111111111111111111111`). -/
namespace EpochSchedule

def MIN_LEN : UInt64 := 33

@[inline] def checkAccount (acc : AccountView) : SolanaM Unit := do
  requireSysvarKey acc 0xee3fdc1817d5a706 0xeb00a3c07ee4d302 0xeddc5b5a47bfb5bf 0x30a37800a4
  let dlen ← LeanSVM.AccountView.dataLen acc
  SolanaM.require (dlen >= MIN_LEN) ProgramError.invalidAccountData

@[inline] def slotsPerEpoch (acc : AccountView) : SolanaM UInt64 := do
  checkAccount acc
  rawLoadU64 (LeanSVM.AccountView.dataPtr acc)

@[inline] def leaderScheduleSlotOffset (acc : AccountView) : SolanaM UInt64 := do
  checkAccount acc
  rawLoadU64 (LeanSVM.AccountView.dataPtr acc + 8)

@[inline] def warmup (acc : AccountView) : SolanaM Bool := do
  checkAccount acc
  let b ← rawLoadU8 (LeanSVM.AccountView.dataPtr acc + 16)
  return (b != 0)

@[inline] def firstNormalEpoch (acc : AccountView) : SolanaM UInt64 := do
  checkAccount acc
  rawLoadU64 (LeanSVM.AccountView.dataPtr acc + 17)

@[inline] def firstNormalSlot (acc : AccountView) : SolanaM UInt64 := do
  checkAccount acc
  rawLoadU64 (LeanSVM.AccountView.dataPtr acc + 25)

end EpochSchedule

/- Zero-copy reader for the `SlotHashes` sysvar account
   (`SysvarS1otHashes111111111111111111111111111`). -/
namespace SlotHashes

def ENTRY_SIZE : UInt64 := 40

@[inline] def checkAccount (acc : AccountView) : SolanaM Unit := do
  requireSysvarKey acc 0xaf0a2f1917d5a706 0x7acc77fbe365f2c6 0x133bbed029c582da 0x2055002d6e
  let dlen ← LeanSVM.AccountView.dataLen acc
  SolanaM.require (dlen >= 8) ProgramError.invalidAccountData

@[inline] def len (acc : AccountView) : SolanaM UInt64 := do
  checkAccount acc
  rawLoadU64 (LeanSVM.AccountView.dataPtr acc)

@[inline] def slotAt (acc : AccountView) (idx : UInt64) : SolanaM UInt64 := do
  checkAccount acc
  let dlen ← LeanSVM.AccountView.dataLen acc
  let dptr := LeanSVM.AccountView.dataPtr acc
  let n ← rawLoadU64 dptr
  SolanaM.require (idx < n) ProgramError.invalidAccountData
  let off := 8 + idx * ENTRY_SIZE
  SolanaM.require (off + ENTRY_SIZE <= dlen) ProgramError.invalidAccountData
  rawLoadU64 (dptr + off)

@[inline] def hashPtrAt (acc : AccountView) (idx : UInt64) : SolanaM Ptr := do
  checkAccount acc
  let dlen ← LeanSVM.AccountView.dataLen acc
  let dptr := LeanSVM.AccountView.dataPtr acc
  let n ← rawLoadU64 dptr
  SolanaM.require (idx < n) ProgramError.invalidAccountData
  let off := 8 + idx * ENTRY_SIZE
  SolanaM.require (off + ENTRY_SIZE <= dlen) ProgramError.invalidAccountData
  return (dptr + off + 8)

end SlotHashes

/- Zero-copy reader for the `Instructions` sysvar account
   (`Sysvar1nstructions1111111111111111111111111`). -/
namespace Instructions

@[inline] def checkAccount (acc : AccountView) : SolanaM Unit := do
  requireSysvarKey acc 0x66d17b1817d5a706 0xc0c2fd5504d4da35 0xa57556218fc624c1 0x85fcbbadb
  let dlen ← LeanSVM.AccountView.dataLen acc
  SolanaM.require (dlen >= 4) ProgramError.invalidAccountData

@[inline] def numInstructions (acc : AccountView) : SolanaM UInt16 := do
  checkAccount acc
  rawLoadU16 (LeanSVM.AccountView.dataPtr acc)

@[inline] def currentIndex (acc : AccountView) : SolanaM UInt16 := do
  checkAccount acc
  let dlen ← LeanSVM.AccountView.dataLen acc
  rawLoadU16 (LeanSVM.AccountView.dataPtr acc + dlen - 2)

@[inline] def instructionOffset (acc : AccountView) (idx : UInt16) : SolanaM UInt64 := do
  checkAccount acc
  let dlen ← LeanSVM.AccountView.dataLen acc
  let dptr := LeanSVM.AccountView.dataPtr acc
  let n ← rawLoadU16 dptr
  SolanaM.require (idx < n) ProgramError.invalidAccountData
  let tblEnd := 2 + (idx.toUInt64 + 1) * 2
  SolanaM.require (tblEnd <= dlen) ProgramError.invalidAccountData
  let off ← rawLoadU16 (dptr + 2 + idx.toUInt64 * 2)
  return off.toUInt64

@[inline] def programIdPtrAt (acc : AccountView) (idx : UInt16) : SolanaM Ptr := do
  let off ← instructionOffset acc idx
  let dlen ← LeanSVM.AccountView.dataLen acc
  let dptr := LeanSVM.AccountView.dataPtr acc
  SolanaM.require (off + 2 <= dlen) ProgramError.invalidAccountData
  let numAccs ← rawLoadU16 (dptr + off)
  let progOff := off + 2 + numAccs.toUInt64 * 33
  SolanaM.require (progOff + 32 <= dlen) ProgramError.invalidAccountData
  return (dptr + progOff)

@[inline] def dataAt (acc : AccountView) (idx : UInt16) : SolanaM (Ptr × UInt16) := do
  let off ← instructionOffset acc idx
  let dlen ← LeanSVM.AccountView.dataLen acc
  let dptr := LeanSVM.AccountView.dataPtr acc
  SolanaM.require (off + 2 <= dlen) ProgramError.invalidAccountData
  let numAccs ← rawLoadU16 (dptr + off)
  let lenOff := off + 2 + numAccs.toUInt64 * 33 + 32
  SolanaM.require (lenOff + 2 <= dlen) ProgramError.invalidAccountData
  let ixLen ← rawLoadU16 (dptr + lenOff)
  let dataOff := lenOff + 2
  SolanaM.require (dataOff + ixLen.toUInt64 <= dlen) ProgramError.invalidAccountData
  return (dptr + dataOff, ixLen)

end Instructions

end Geppetto.Sysvar

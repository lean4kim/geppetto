/-
  Geppetto.Error
  Pinocchio-style Solana `ProgramError` codes and lightweight guard combinators.
-/
import LeanSVM

namespace Geppetto

open LeanSVM

namespace ProgramError
  abbrev success                   : UInt64 := Err.success
  abbrev customBase                : UInt64 := Err.customBase
  abbrev invalidArgument           : UInt64 := Err.invalidArgument
  abbrev invalidInstructionData    : UInt64 := Err.invalidInstructionData
  abbrev invalidAccountData        : UInt64 := Err.invalidAccountData
  abbrev accountDataTooSmall       : UInt64 := Err.accountDataTooSmall
  abbrev insufficientFunds         : UInt64 := Err.insufficientFunds
  abbrev incorrectProgramId        : UInt64 := Err.incorrectProgramId
  abbrev missingRequiredSignature  : UInt64 := Err.missingRequiredSignature
  abbrev accountAlreadyInitialized : UInt64 := Err.accountAlreadyInitialized
  abbrev uninitializedAccount      : UInt64 := Err.uninitializedAccount
  abbrev notEnoughAccountKeys      : UInt64 := Err.notEnoughAccountKeys
  abbrev accountBorrowFailed       : UInt64 := Err.accountBorrowFailed
  abbrev maxSeedLengthExceeded     : UInt64 := Err.maxSeedLengthExceeded
  abbrev invalidSeeds              : UInt64 := Err.invalidSeeds
  abbrev borshIoError              : UInt64 := Err.borshIoError
  abbrev accountNotRentExempt      : UInt64 := Err.accountNotRentExempt
  abbrev unsupportedSysvar         : UInt64 := Err.unsupportedSysvar
  abbrev illegalOwner              : UInt64 := Err.illegalOwner
  abbrev maxAccountsDataAlloc      : UInt64 := Err.maxAccountsDataAlloc
  abbrev invalidRealloc            : UInt64 := Err.invalidRealloc
  abbrev arithmeticOverflow        : UInt64 := Err.arithmeticOverflow

  /-- Encode a non-zero custom `UInt32` error code into `r0`. -/
  @[inline] def custom (code : UInt32) : UInt64 := Err.custom code
end ProgramError

/-- Fail with `err` if `cond` is false. -/
@[inline] def require (cond : Bool) (err : UInt64) : SolanaM Unit :=
  SolanaM.require cond err

/-- Fail immediately with `err`. -/
@[inline] def fail {α : Type} (err : UInt64) : SolanaM α :=
  SolanaM.fail err

end Geppetto

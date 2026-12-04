/-
  Geppetto.AccountView
  Pinocchio-style zero-copy `AccountView` validation, lamport, and data helpers.
-/
import LeanSVM
import Geppetto.Error
import Geppetto.Slice

namespace Geppetto.AccountView

open LeanSVM

/-- Require that `acc` signed the transaction (`MissingRequiredSignature`). -/
@[inline] def requireSigner (acc : AccountView) (err : UInt64 := ProgramError.missingRequiredSignature) :
    SolanaM Unit :=
  LeanSVM.requireSigner acc err

/-- Require that `acc` is writable (`InvalidAccountData` by default). -/
@[inline] def requireWritable (acc : AccountView) (err : UInt64 := ProgramError.invalidAccountData) :
    SolanaM Unit :=
  LeanSVM.requireWritable acc err

/-- Require that `acc` is owned by `expectedOwnerPtr` (`IllegalOwner` by default). -/
@[inline] def requireOwner (acc : AccountView) (expectedOwnerPtr : Ptr)
    (err : UInt64 := ProgramError.illegalOwner) : SolanaM Unit := do
  let ok ← pubkeyEq (LeanSVM.AccountView.ownerPtr acc) expectedOwnerPtr
  SolanaM.require ok err

/-- Require that `acc.key == expectedKeyPtr` (`InvalidAccountData` by default). -/
@[inline] def requireKeyEq (acc : AccountView) (expectedKeyPtr : Ptr)
    (err : UInt64 := ProgramError.invalidAccountData) : SolanaM Unit :=
  LeanSVM.requireKeyEq acc expectedKeyPtr err

/-- Require that `acc1.key != acc2.key` (`InvalidAccountData` by default). -/
@[inline] def requireKeyNe (acc1 acc2 : AccountView)
    (err : UInt64 := ProgramError.invalidAccountData) : SolanaM Unit :=
  LeanSVM.requireKeyNe acc1 acc2 err

/-- Require that `acc` is a full non-duplicate account entry (`[acc + 0] == 0xFF`). -/
@[inline] def requireNonDup (acc : AccountView) (err : UInt64 := ProgramError.invalidAccountData) :
    SolanaM Unit :=
  LeanSVM.AccountView.requireNonDup acc err

/-- Resolve an account slot that may alias an earlier non-duplicate `prevAcc` at index `prevIdx`. -/
@[inline] def resolveDup (acc : AccountView) (prevIdx : UInt8) (prevAcc : AccountView)
    (err : UInt64 := ProgramError.invalidAccountData) : SolanaM AccountView :=
  LeanSVM.AccountView.resolveDup acc prevIdx prevAcc err

/-- Require exact account data length (`AccountDataTooSmall` by default). -/
@[inline] def requireDataLen (acc : AccountView) (expectedLen : UInt64)
    (err : UInt64 := ProgramError.accountDataTooSmall) : SolanaM Unit := do
  let len ← LeanSVM.AccountView.dataLen acc
  SolanaM.require (len == expectedLen) err

/-- Require minimum account data length (`AccountDataTooSmall` by default). -/
@[inline] def requireMinDataLen (acc : AccountView) (minLen : UInt64)
    (err : UInt64 := ProgramError.accountDataTooSmall) : SolanaM Unit := do
  let len ← LeanSVM.AccountView.dataLen acc
  SolanaM.require (len >= minLen) err

/-- Require that `acc` is empty (`data_len == 0` and `lamports == 0`, `AccountAlreadyInitialized`). -/
@[inline] def requireEmpty (acc : AccountView)
    (err : UInt64 := ProgramError.accountAlreadyInitialized) : SolanaM Unit := do
  let len ← LeanSVM.AccountView.dataLen acc
  let lam ← LeanSVM.AccountView.lamports acc
  SolanaM.require (len == 0 && lam == 0) err

/-- Require that `acc` has zero data (`data_len == 0`) and is owned by the System Program
    (all-zero 32-byte pubkey), allowing preexisting lamports (immune to prefund griefing). -/
@[inline] def requireZeroDataSystem (acc : AccountView)
    (err : UInt64 := ProgramError.accountAlreadyInitialized) : SolanaM Unit := do
  let len ← LeanSVM.AccountView.dataLen acc
  let o := LeanSVM.AccountView.ownerPtr acc
  let w0 ← loadU64 o 0
  let w1 ← loadU64 o 8
  let w2 ← loadU64 o 16
  let w3 ← loadU64 o 24
  SolanaM.require (len == 0 && w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0) err

abbrev MAX_PERMITTED_DATA_INCREASE : UInt64 := 10240

/-- Resize `acc`'s logical data length in place (`data_len := newLen`), enforcing Agave's
    `MAX_PERMITTED_DATA_INCREASE` (10 KiB) growth cap and zero-filling newly exposed bytes.
    Note: call after parsing all subsequent accounts so `nextCursor` strides are unaffected. -/
@[noinline] def resize (acc : AccountView) (newLen : UInt64) : SolanaM Unit := do
  requireWritable acc
  let curLen ← LeanSVM.AccountView.dataLen acc
  if newLen > curLen then do
    let delta := newLen - curLen
    SolanaM.require (delta <= MAX_PERMITTED_DATA_INCREASE) ProgramError.invalidAccountData
    sysMemset (LeanSVM.AccountView.dataPtr acc + curLen) 0 delta
  rawStoreU64 (acc + ABI.accDataLenOffset) newLen

/-- Require that `acc` is executable (`IncorrectProgramId` by default). -/
@[inline] def requireExecutable (acc : AccountView)
    (err : UInt64 := ProgramError.incorrectProgramId) : SolanaM Unit := do
  let exec ← LeanSVM.AccountView.isExecutable acc
  SolanaM.require exec err

/-- Direct lamport transfer from `src` to `dst` (for program-owned `src` accounts).
    Checks `src` has at least `amount` lamports and avoids overflow on `dst`. -/
@[noinline] def transferLamports (src dst : AccountView) (amount : UInt64) : SolanaM Unit := do
  let same ← pubkeyEq (LeanSVM.AccountView.keyPtr src) (LeanSVM.AccountView.keyPtr dst)
  SolanaM.require (!same) ProgramError.invalidAccountData
  let srcLam ← LeanSVM.AccountView.lamports src
  let dstLam ← LeanSVM.AccountView.lamports dst
  SolanaM.require (srcLam >= amount) ProgramError.insufficientFunds
  let newDst ← checkedAdd64 dstLam amount
  LeanSVM.AccountView.setLamports src (srcLam - amount)
  LeanSVM.AccountView.setLamports dst newDst

/-- Safely close a program-owned account `target` in O(1) by:
    1. Draining all lamports from `target` to `recipient`
    2. Zeroing the 8-byte discriminator prefix (if `data_len >= 8`) and setting `data_len := 0`
    3. Re-assigning `target.owner` to the System Program (32 zero bytes).
    Note: call after parsing all subsequent accounts so `nextCursor` strides are unaffected. -/
@[noinline] def close (target recipient : AccountView) : SolanaM Unit := do
  requireWritable target
  requireWritable recipient
  let same ← pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient)
  SolanaM.require (!same) ProgramError.invalidAccountData
  let lam ← LeanSVM.AccountView.lamports target
  let recLam ← LeanSVM.AccountView.lamports recipient
  let newRecLam ← checkedAdd64 recLam lam
  LeanSVM.AccountView.setLamports target 0
  LeanSVM.AccountView.setLamports recipient newRecLam
  let dlen ← LeanSVM.AccountView.dataLen target
  if dlen >= 8 then
    rawStoreU64 (LeanSVM.AccountView.dataPtr target) 0
  rawStoreU64 (target + ABI.accDataLenOffset) 0
  -- Assign owner to System Program (all-zero 32-byte pubkey)
  let owner := LeanSVM.AccountView.ownerPtr target
  rawStoreU64 owner 0
  rawStoreU64 (owner + 8) 0
  rawStoreU64 (owner + 16) 0
  rawStoreU64 (owner + 24) 0

end Geppetto.AccountView

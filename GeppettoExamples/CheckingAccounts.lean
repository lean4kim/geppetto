/-
  Examples.CheckingAccounts
  Mirrors `solana-foundation/program-examples/basics/checking-accounts/pinocchio`:
  Validates payer (signer), accountToCreate/check (writable, owned by this program, 8-byte data).
-/
import Geppetto

namespace GeppettoExamples.CheckingAccounts

open LeanSVM
open Geppetto

private def sumRemainingLoop (c : Geppetto.Entrypoint.AccountCursor) (acc : UInt64)
    (fuel : Nat) : SolanaM UInt64 := do
  if c.remaining == 0 then
    return acc
  else
    match fuel with
    | 0 => Geppetto.fail ProgramError.invalidArgument
    | fuel' + 1 => do
      let (v, c') ← c.next
      let l ← LeanSVM.AccountView.lamports v
      sumRemainingLoop c' (acc + l) fuel'

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (ix, progId) ← Input.parse0 input
  if ix.len == 0 then
    let (payer, acc, _ix2, _progId2) ← Input.parseStrict2 input ProgramError.invalidAccountData
    Geppetto.AccountView.requireSigner payer
    Geppetto.AccountView.requireWritable acc
    Geppetto.AccountView.requireOwner acc progId
    Geppetto.AccountView.requireDataLen acc 8
    Geppetto.Log.msg "CheckingAccounts: all checks passed"
  else
    let (tag, payloadPtr, payloadLen) ← Geppetto.Entrypoint.splitTag1 ix.ptr ix.len
    if tag == 1 then
      let c ← Geppetto.Entrypoint.AccountCursor.fromInput input
      let (dest, c') ← c.next
      let destW ← Geppetto.Safe.checkWritable dest
      Geppetto.AccountView.requireOwner destW.raw progId
      Geppetto.AccountView.requireMinDataLen destW.raw 8
      let total ← sumRemainingLoop c' 0 64
      rawStoreU64 (LeanSVM.AccountView.dataPtr destW.raw) total
    else if tag == 2 then
      let (outAcc, epochAcc, ixSysvar, _ix2, _progId2) ←
        Input.parseStrict3 input ProgramError.invalidAccountData
      let outW ← Geppetto.Safe.checkWritable outAcc
      Geppetto.AccountView.requireOwner outW.raw progId
      Geppetto.AccountView.requireMinDataLen outW.raw 8
      let slots ← Geppetto.Sysvar.EpochSchedule.slotsPerEpoch epochAcc
      let nIx ← Geppetto.Sysvar.Instructions.numInstructions ixSysvar
      let curIdx ← Geppetto.Sysvar.Instructions.currentIndex ixSysvar
      rawStoreU64 (LeanSVM.AccountView.dataPtr outW.raw)
        (slots + nIx.toUInt64 * 1000 + curIdx.toUInt64)
    else if tag == 3 then
      let (outAcc, pdaAcc, userAcc, _ix2, _progId2) ←
        Input.parseStrict3 input ProgramError.invalidAccountData
      let outW ← Geppetto.Safe.checkWritable outAcc
      Geppetto.AccountView.requireOwner outW.raw progId
      Geppetto.AccountView.requireMinDataLen outW.raw 8
      Geppetto.require (payloadLen == 4) ProgramError.invalidInstructionData
      let (_, bump) ← Geppetto.Safe.checkCanonicalPda2 pdaAcc progId payloadPtr 4
        (LeanSVM.AccountView.keyPtr userAcc) 32
      Geppetto.Pda.requirePda2 (LeanSVM.AccountView.keyPtr pdaAcc) progId payloadPtr 4
        (LeanSVM.AccountView.keyPtr userAcc) 32 bump
      rawStoreU64 (LeanSVM.AccountView.dataPtr outW.raw) bump.toUInt64
    else if tag == 4 then
      let (outAcc, _ix2, _progId2) ←
        Input.parseStrict1 input ProgramError.invalidAccountData
      let outW ← Geppetto.Safe.checkWritable outAcc
      Geppetto.AccountView.requireOwner outW.raw progId
      Geppetto.AccountView.requireMinDataLen outW.raw 8
      Geppetto.require (payloadLen == 8) ProgramError.invalidInstructionData
      Geppetto.Log.setReturnData payloadPtr 8
      let probeLen ← Geppetto.Log.returnDataLen
      Geppetto.require (probeLen == 8) ProgramError.invalidAccountData
      let actualLen ← Geppetto.Log.getReturnDataChecked progId (LeanSVM.AccountView.dataPtr outW.raw) 8
      Geppetto.require (actualLen == 8) ProgramError.invalidAccountData
    else
      Geppetto.fail ProgramError.invalidInstructionData

end GeppettoExamples.CheckingAccounts

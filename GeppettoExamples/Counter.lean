/-
  GeppettoExamples.Counter
  Mirrors `solana-foundation/program-examples/basics/counter/pinocchio` using `account_struct`.
-/
import Geppetto

namespace GeppettoExamples.Counter

open LeanSVM
open Geppetto

account_struct CounterState where
  count     : u64
  authority : pubkey

abbrev COUNTER_SIZE  : UInt64 := CounterState.SIZE
abbrev OFF_COUNT     : UInt64 := CounterState.off_count
abbrev OFF_AUTHORITY : UInt64 := CounterState.off_authority

abbrev IX_INIT : UInt8 := 0
abbrev IX_INC  : UInt8 := 1
abbrev IX_DEC  : UInt8 := 2

@[inline] def readCount (acc : LeanSVM.AccountView) : SolanaM UInt64 :=
  CounterState.read_count acc

@[inline] def writeCount (acc : LeanSVM.AccountView) (v : UInt64) : SolanaM Unit :=
  CounterState.write_count acc v

@[noinline] def handleInit (counter authority : LeanSVM.AccountView) (progId : Ptr)
    (payloadPtr payloadLen : UInt64) : SolanaM Unit := do
  Geppetto.AccountView.requireWritable counter
  Geppetto.AccountView.requireOwner counter progId
  Geppetto.AccountView.requireDataLen counter CounterState.SIZE
  Geppetto.AccountView.requireSigner authority
  let (initialCount, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  CounterState.write_count counter initialCount
  CounterState.write_authority counter (LeanSVM.AccountView.keyPtr authority)

@[inline] def handleInc (counter authority : LeanSVM.AccountView) (progId : Ptr) :
    SolanaM Unit := do
  Geppetto.AccountView.requireWritable counter
  Geppetto.AccountView.requireOwner counter progId
  Geppetto.AccountView.requireDataLen counter CounterState.SIZE
  Geppetto.AccountView.requireSigner authority
  let authOk ← pubkeyEq (CounterState.ptr_authority counter) (LeanSVM.AccountView.keyPtr authority)
  Geppetto.require authOk ProgramError.missingRequiredSignature
  let cur ← CounterState.read_count counter
  let next ← checkedAdd64 cur 1
  CounterState.write_count counter next

@[inline] def handleDec (counter authority : LeanSVM.AccountView) (progId : Ptr) :
    SolanaM Unit := do
  Geppetto.AccountView.requireWritable counter
  Geppetto.AccountView.requireOwner counter progId
  Geppetto.AccountView.requireDataLen counter CounterState.SIZE
  Geppetto.AccountView.requireSigner authority
  let authOk ← pubkeyEq (CounterState.ptr_authority counter) (LeanSVM.AccountView.keyPtr authority)
  Geppetto.require authOk ProgramError.missingRequiredSignature
  let cur ← CounterState.read_count counter
  Geppetto.require (cur > 0) ProgramError.arithmeticOverflow
  CounterState.write_count counter (cur - 1)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (counter, authority, ix, progId) ←
    Input.parseStrict2 input ProgramError.invalidAccountData
  let (tag, payloadPtr, payloadLen) ← Geppetto.Entrypoint.splitTag1 ix.ptr ix.len
  if tag == IX_INIT then
    handleInit counter authority progId payloadPtr payloadLen
  else if tag == IX_INC then
    handleInc counter authority progId
  else if tag == IX_DEC then
    handleDec counter authority progId
  else
    Geppetto.fail ProgramError.invalidInstructionData

end GeppettoExamples.Counter

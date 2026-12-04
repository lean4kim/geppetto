/-
  Examples.Counter
  Mirrors `solana-foundation/program-examples/basics/counter/pinocchio`:
  Zero-copy Counter account layout (40 bytes):
    [0..8)   count     : UInt64 (LE)
    [8..40)  authority : Pubkey (32B)
  Instructions:
    tag 0 : Initialize(initialCount : UInt64) — accounts: [counter (W), authority (S)]
    tag 1 : Increment                         — accounts: [counter (W), authority (S)]
    tag 2 : Decrement                         — accounts: [counter (W), authority (S)]
-/
import Geppetto

namespace GeppettoExamples.Counter

open LeanSVM
open Geppetto

abbrev COUNTER_SIZE : UInt64 := 40
abbrev OFF_COUNT     : UInt64 := 0
abbrev OFF_AUTHORITY : UInt64 := 8

abbrev IX_INIT : UInt8 := 0
abbrev IX_INC  : UInt8 := 1
abbrev IX_DEC  : UInt8 := 2

@[inline] def readCount (acc : LeanSVM.AccountView) : SolanaM UInt64 :=
  LeanSVM.AccountView.readDataU64 acc OFF_COUNT

@[inline] def writeCount (acc : LeanSVM.AccountView) (v : UInt64) : SolanaM Unit :=
  LeanSVM.AccountView.writeDataU64 acc OFF_COUNT v

@[noinline] def handleInit (counter authority : LeanSVM.AccountView) (progId : Ptr)
    (payloadPtr payloadLen : UInt64) : SolanaM Unit := do
  Geppetto.AccountView.requireWritable counter
  Geppetto.AccountView.requireOwner counter progId
  Geppetto.AccountView.requireDataLen counter COUNTER_SIZE
  Geppetto.AccountView.requireSigner authority
  let (initialCount, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  writeCount counter initialCount
  pubkeyCopy (LeanSVM.AccountView.dataPtr counter + OFF_AUTHORITY)
    (LeanSVM.AccountView.keyPtr authority)

@[noinline] def handleInc (counter authority : LeanSVM.AccountView) (progId : Ptr) :
    SolanaM Unit := do
  Geppetto.AccountView.requireWritable counter
  Geppetto.AccountView.requireOwner counter progId
  Geppetto.AccountView.requireDataLen counter COUNTER_SIZE
  Geppetto.AccountView.requireSigner authority
  let authOk ← pubkeyEq (LeanSVM.AccountView.dataPtr counter + OFF_AUTHORITY)
    (LeanSVM.AccountView.keyPtr authority)
  Geppetto.require authOk ProgramError.missingRequiredSignature
  let cur ← readCount counter
  let next ← checkedAdd64 cur 1
  writeCount counter next

@[noinline] def handleDec (counter authority : LeanSVM.AccountView) (progId : Ptr) :
    SolanaM Unit := do
  Geppetto.AccountView.requireWritable counter
  Geppetto.AccountView.requireOwner counter progId
  Geppetto.AccountView.requireDataLen counter COUNTER_SIZE
  Geppetto.AccountView.requireSigner authority
  let authOk ← pubkeyEq (LeanSVM.AccountView.dataPtr counter + OFF_AUTHORITY)
    (LeanSVM.AccountView.keyPtr authority)
  Geppetto.require authOk ProgramError.missingRequiredSignature
  let cur ← readCount counter
  Geppetto.require (cur > 0) ProgramError.arithmeticOverflow
  writeCount counter (cur - 1)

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

/-
  GeppettoExamples.AnchorCounter
  Optional Anchor-flavor Counter built on `Geppetto.Anchor` (desugaring to Geppetto core).
  Account layout (48 bytes):
    [0..8)   discriminator : UInt64 (`ACCOUNT_DISC`)
    [8..16)  count         : UInt64
    [16..48) authority     : Pubkey
  Instructions (8-byte Anchor discriminators):
    IX_INIT : 0x0100000000000001
    IX_INC  : 0x0100000000000002
    IX_DEC  : 0x0100000000000003
-/
import Geppetto
import Geppetto.Anchor

namespace GeppettoExamples.AnchorCounter

open LeanSVM
open Geppetto

abbrev ACCOUNT_DISC : UInt64 := 0x434f554e54455231 -- "COUNTER1"
abbrev COUNTER_SIZE : UInt64 := 48
abbrev OFF_COUNT    : UInt64 := 8
abbrev OFF_AUTH     : UInt64 := 16

abbrev IX_INIT : UInt64 := 0x0100000000000001
abbrev IX_INC  : UInt64 := 0x0100000000000002
abbrev IX_DEC  : UInt64 := 0x0100000000000003

@[noinline] def initCounter (counter authority : LeanSVM.AccountView) (progId : Ptr)
    (payloadPtr payloadLen : UInt64) : SolanaM Unit := do
  Geppetto.Anchor.requireUninitializedAccount counter progId COUNTER_SIZE
  Geppetto.AccountView.requireSigner authority
  let (initialCount, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  Geppetto.Anchor.writeDiscriminator counter ACCOUNT_DISC
  LeanSVM.AccountView.writeDataU64 counter OFF_COUNT initialCount
  pubkeyCopy (LeanSVM.AccountView.dataPtr counter + OFF_AUTH) (LeanSVM.AccountView.keyPtr authority)

@[noinline] def increment (counter authority : LeanSVM.AccountView) (progId : Ptr) :
    SolanaM Unit := do
  Geppetto.Anchor.requireAccount counter progId COUNTER_SIZE ACCOUNT_DISC
  Geppetto.AccountView.requireSigner authority
  Geppetto.Anchor.requireHasOne counter OFF_AUTH authority
  let cur ← LeanSVM.AccountView.readDataU64 counter OFF_COUNT
  let next ← checkedAdd64 cur 1
  LeanSVM.AccountView.writeDataU64 counter OFF_COUNT next

@[noinline] def decrement (counter authority : LeanSVM.AccountView) (progId : Ptr) :
    SolanaM Unit := do
  Geppetto.Anchor.requireAccount counter progId COUNTER_SIZE ACCOUNT_DISC
  Geppetto.AccountView.requireSigner authority
  Geppetto.Anchor.requireHasOne counter OFF_AUTH authority
  let cur ← LeanSVM.AccountView.readDataU64 counter OFF_COUNT
  Geppetto.require (cur > 0) ProgramError.arithmeticOverflow
  LeanSVM.AccountView.writeDataU64 counter OFF_COUNT (cur - 1)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (counter, authority, ix, progId) ←
    Input.parseStrict2 input ProgramError.invalidAccountData
  let (disc, payloadPtr, payloadLen) ← Geppetto.Anchor.splitIx ix.ptr ix.len
  if disc == IX_INIT then
    initCounter counter authority progId payloadPtr payloadLen
  else if disc == IX_INC then
    increment counter authority progId
  else if disc == IX_DEC then
    decrement counter authority progId
  else
    Geppetto.fail ProgramError.invalidInstructionData

end GeppettoExamples.AnchorCounter

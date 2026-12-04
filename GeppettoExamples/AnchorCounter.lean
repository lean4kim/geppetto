/-
  GeppettoExamples.AnchorCounter
  Optional Anchor-flavor Counter using `anchor_init_ctx` and `anchor_update_ctx` macros,
  which auto-generate account validation, JSON IDL account metadata, AND formal proofs.
-/
import Geppetto
import Geppetto.Anchor

namespace GeppettoExamples.AnchorCounter

open LeanSVM
open Geppetto
open Geppetto.Anchor.Idl

abbrev ACCOUNT_DISC : UInt64 := 0x434f554e54455231 -- "COUNTER1"
abbrev COUNTER_SIZE : UInt64 := 48
abbrev OFF_COUNT    : UInt64 := 8
abbrev OFF_AUTH     : UInt64 := 16

abbrev IX_INIT : UInt64 := 0x0100000000000001
abbrev IX_INC  : UInt64 := 0x0100000000000002
abbrev IX_DEC  : UInt64 := 0x0100000000000003

anchor_accounts InitCounter (progId) where
  counter   : [@mut, @owner, @size COUNTER_SIZE]
  authority : [@signer]

anchor_accounts UpdateCounter (progId) where
  counter   : [@mut, @owner, @size COUNTER_SIZE, @disc ACCOUNT_DISC]
  authority : [@signer, @has_one counter OFF_AUTH]

/-- Anchor-compatible JSON IDL definition using macro-generated `idlAccounts`. -/
def idlSpec : IdlSpec :=
  { address := "11111111111111111111111111111111"
    name := "anchor_counter"
    instructions :=
      [ { name := "initialize"
          discriminator := u64ToDiscBytes IX_INIT
          accounts := InitCounter.idlAccounts
          args := [{ name := "initial_count", ty := .u64 }] },
        { name := "increment"
          discriminator := u64ToDiscBytes IX_INC
          accounts := UpdateCounter.idlAccounts
          args := [] },
        { name := "decrement"
          discriminator := u64ToDiscBytes IX_DEC
          accounts := UpdateCounter.idlAccounts
          args := [] } ]
    accounts :=
      [ { name := "Counter"
          discriminator := u64ToDiscBytes ACCOUNT_DISC
          fields :=
            [ { name := "count", ty := .u64 },
              { name := "authority", ty := .pubkey } ] } ] }

@[noinline] def initCounter (counter authority : LeanSVM.AccountView) (progId : Ptr)
    (payloadPtr payloadLen : UInt64) : SolanaM Unit := do
  InitCounter.validate counter authority progId
  let (initialCount, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  Geppetto.Anchor.writeDiscriminator counter ACCOUNT_DISC
  LeanSVM.AccountView.writeDataU64 counter OFF_COUNT initialCount
  pubkeyCopy (LeanSVM.AccountView.dataPtr counter + OFF_AUTH) (LeanSVM.AccountView.keyPtr authority)

@[noinline] def increment (counter authority : LeanSVM.AccountView) (progId : Ptr) :
    SolanaM Unit := do
  UpdateCounter.validate counter authority progId
  let cur ← LeanSVM.AccountView.readDataU64 counter OFF_COUNT
  let next ← checkedAdd64 cur 1
  LeanSVM.AccountView.writeDataU64 counter OFF_COUNT next

@[noinline] def decrement (counter authority : LeanSVM.AccountView) (progId : Ptr) :
    SolanaM Unit := do
  UpdateCounter.validate counter authority progId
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

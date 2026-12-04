/-
  GeppettoExamples.AnchorCounter
  Optional Anchor-flavor Counter using `account_struct` and `anchor_accounts` macros,
  which auto-generate zero-copy accessors, account validation, JSON IDL metadata, AND formal proofs.
-/
import Geppetto
import Geppetto.Anchor

namespace GeppettoExamples.AnchorCounter

open LeanSVM
open Geppetto
open Geppetto.Anchor.Idl

account_struct Counter (@disc (anchor_acc_disc! "Counter")) where
  count     : u64
  authority : pubkey

abbrev ACCOUNT_DISC : UInt64 := Counter.DISC
abbrev COUNTER_SIZE : UInt64 := Counter.SIZE
abbrev OFF_COUNT    : UInt64 := Counter.off_count
abbrev OFF_AUTH     : UInt64 := Counter.off_authority

abbrev IX_INIT : UInt64 := anchor_ix_disc! "initialize"
abbrev IX_INC  : UInt64 := anchor_ix_disc! "increment"
abbrev IX_DEC  : UInt64 := anchor_ix_disc! "decrement"

anchor_accounts InitCounter (progId) where
  counter   : [@mut, @owner, @size Counter.SIZE]
  authority : [@signer]

anchor_accounts UpdateCounter (progId) where
  counter   : [@mut, @owner, @size Counter.SIZE, @disc Counter.DISC]
  authority : [@signer, @has_one counter Counter.off_authority]

/-- Anchor-compatible JSON IDL definition using macro-generated `idlAccounts` and `Counter.idlAccount`. -/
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
    accounts := [Counter.idlAccount] }

@[noinline] def initCounter (counter authority : LeanSVM.AccountView) (progId : Ptr)
    (payloadPtr payloadLen : UInt64) : SolanaM Unit := do
  InitCounter.validate counter authority progId
  let (initialCount, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  Geppetto.Anchor.writeDiscriminator counter Counter.DISC
  Counter.write_count counter initialCount
  Counter.write_authority counter (LeanSVM.AccountView.keyPtr authority)

@[noinline] def increment (counter authority : LeanSVM.AccountView) (progId : Ptr) :
    SolanaM Unit := do
  UpdateCounter.validate counter authority progId
  let cur ← Counter.read_count counter
  let next ← checkedAdd64 cur 1
  Counter.write_count counter next

@[noinline] def decrement (counter authority : LeanSVM.AccountView) (progId : Ptr) :
    SolanaM Unit := do
  UpdateCounter.validate counter authority progId
  let cur ← Counter.read_count counter
  Geppetto.require (cur > 0) ProgramError.arithmeticOverflow
  Counter.write_count counter (cur - 1)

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

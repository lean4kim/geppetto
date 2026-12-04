/-
  Examples.CloseAccount
  Mirrors `solana-foundation/program-examples/basics/close-account/pinocchio`:
  Closes a program-owned account (40-byte state with authority at [0..32)),
  verifying authority signature, draining lamports, zeroing data, and resetting owner.
-/
import Geppetto

namespace GeppettoExamples.CloseAccount

open LeanSVM
open Geppetto

abbrev STATE_SIZE : UInt64 := 32

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (target, recipient, authority, _ix, progId) ←
    Input.parseStrict3 input ProgramError.invalidAccountData
  Geppetto.AccountView.requireOwner target progId
  Geppetto.AccountView.requireMinDataLen target STATE_SIZE
  Geppetto.AccountView.requireSigner authority
  let authOk ← pubkeyEq (LeanSVM.AccountView.dataPtr target) (LeanSVM.AccountView.keyPtr authority)
  Geppetto.require authOk ProgramError.missingRequiredSignature
  Geppetto.AccountView.close target recipient

end GeppettoExamples.CloseAccount

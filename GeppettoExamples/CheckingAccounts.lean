/-
  Examples.CheckingAccounts
  Mirrors `solana-foundation/program-examples/basics/checking-accounts/pinocchio`:
  Validates payer (signer), accountToCreate/check (writable, owned by this program, 8-byte data).
-/
import Geppetto

namespace GeppettoExamples.CheckingAccounts

open LeanSVM
open Geppetto

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (payer, acc, _ix, progId) ← Input.parseStrict2 input ProgramError.invalidAccountData
  Geppetto.AccountView.requireSigner payer
  Geppetto.AccountView.requireWritable acc
  Geppetto.AccountView.requireOwner acc progId
  Geppetto.AccountView.requireDataLen acc 8
  Geppetto.Log.msg "CheckingAccounts: all checks passed"

end GeppettoExamples.CheckingAccounts

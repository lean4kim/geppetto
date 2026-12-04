/-
  GeppettoExamples.CreateAccount
  Mirrors `solana-foundation/program-examples/basics/create-account/pinocchio`:
  Creates a new account via `Geppetto.System.createAccount` CPI.
  Accounts: [payer (W,S), new_account (W,S), system_program]
  Ix data:  [space: u64_le] (8 bytes)
-/
import Geppetto

namespace GeppettoExamples.CreateAccount

open LeanSVM
open Geppetto

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (payer, newAcc, sysProg, ix, progId) ←
    Input.parseStrict3 input ProgramError.invalidAccountData
  Geppetto.AccountView.requireSigner payer
  Geppetto.AccountView.requireWritable payer
  Geppetto.AccountView.requireSigner newAcc
  Geppetto.AccountView.requireWritable newAcc
  Geppetto.System.checkProgram sysProg
  let (space, _) ← Geppetto.Slice.readU64 ix.ptr ix.len 0
  let lamports := Geppetto.System.rentExemptMinimum space
  Geppetto.System.createAccount sysProg payer newAcc lamports space progId

end GeppettoExamples.CreateAccount

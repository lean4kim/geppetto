/-
  GeppettoExamples.TokenTransfer
  Mirrors `pinocchio-token` TransferChecked CPI example:
  Accounts: [source (W), mint, destination (W), authority (S), token_program]
  Ix data:  [amount: u64_le] (8 bytes)
-/
import Geppetto

namespace GeppettoExamples.TokenTransfer

open LeanSVM
open Geppetto

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (source, mint, dest, authority, tokProg, ix, _progId) ←
    Input.parseStrict5 input ProgramError.invalidAccountData
  Geppetto.AccountView.requireWritable source
  Geppetto.AccountView.requireWritable dest
  Geppetto.AccountView.requireSigner authority
  Geppetto.Token.checkProgramOr2022 tokProg
  Geppetto.AccountView.requireMinDataLen mint Geppetto.Token.MINT_LEN
  let (amount, _) ← Geppetto.Slice.readU64 ix.ptr ix.len 0
  let decimals ← Geppetto.Token.mintDecimals mint
  Geppetto.Token.transferChecked tokProg source mint dest authority amount decimals

end GeppettoExamples.TokenTransfer

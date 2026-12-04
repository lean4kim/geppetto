/-
  GeppettoExamples.MintAndBurn
  SPL Token MintTo (tag 0) and Burn (tag 1) CPI example using `Geppetto.Token`.
  Accounts:
    tag 0 (MintTo): [mint(W), dest(W), mintAuthority(S), tokProg]
    tag 1 (Burn):   [account(W), mint(W), authority(S), tokProg]
-/
import Geppetto

namespace GeppettoExamples.MintAndBurn

open LeanSVM
open Geppetto

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (acc0, acc1, acc2, tokProg, ix, _progId) ←
    Input.parseStrict4 input ProgramError.invalidAccountData
  let (tag, payloadPtr, payloadLen) ← Geppetto.Entrypoint.splitTag1 ix.ptr ix.len
  let (amount, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  Geppetto.Token.checkProgramOr2022 tokProg
  Geppetto.AccountView.requireWritable acc0
  Geppetto.AccountView.requireWritable acc1
  Geppetto.AccountView.requireSigner acc2
  if tag == 0 then
    Geppetto.Token.mintTo tokProg acc0 acc1 acc2 amount
  else if tag == 1 then
    Geppetto.Token.burn tokProg acc0 acc1 acc2 amount
  else
    Geppetto.fail ProgramError.invalidInstructionData

end GeppettoExamples.MintAndBurn

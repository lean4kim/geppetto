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
  let tokProgV ← Geppetto.Safe.checkTokenOr2022Prog tokProg
  let acc0W ← Geppetto.Safe.checkWritable acc0
  let acc1W ← Geppetto.Safe.checkWritable acc1
  let acc2S ← Geppetto.Safe.checkSigner acc2
  if tag == 0 then
    Geppetto.Token.mintTo tokProgV.raw acc0W.raw acc1W.raw acc2S.raw amount
  else if tag == 1 then
    Geppetto.Safe.tokenBurn tokProgV acc0W acc1W acc2S amount
  else
    Geppetto.fail ProgramError.invalidInstructionData

end GeppettoExamples.MintAndBurn

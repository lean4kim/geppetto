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
  let tokProgV ← Geppetto.Safe.checkTokenOr2022Prog tokProg
  let acc0W ← Geppetto.Safe.checkWritable acc0
  if tag == 0 then
    let (amount, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
    let acc1W ← Geppetto.Safe.checkWritable acc1
    let acc2S ← Geppetto.Safe.checkSigner acc2
    Geppetto.Token.mintTo tokProgV.raw acc0W.raw acc1W.raw acc2S.raw amount
  else if tag == 1 then
    let (amount, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
    let acc1W ← Geppetto.Safe.checkWritable acc1
    let acc2S ← Geppetto.Safe.checkSigner acc2
    Geppetto.Safe.tokenBurn tokProgV acc0W acc1W acc2S amount
  else if tag == 2 then
    let (amount, off1) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
    let (decimals, _) ← Geppetto.Slice.readU8 payloadPtr payloadLen off1
    let acc1W ← Geppetto.Safe.checkWritable acc1
    let acc2S ← Geppetto.Safe.checkSigner acc2
    Geppetto.Token.mintToChecked tokProgV.raw acc0W.raw acc1W.raw acc2S.raw amount decimals
  else if tag == 3 then
    let (amount, off1) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
    let (decimals, _) ← Geppetto.Slice.readU8 payloadPtr payloadLen off1
    let acc1W ← Geppetto.Safe.checkWritable acc1
    let acc2S ← Geppetto.Safe.checkSigner acc2
    Geppetto.Token.burnChecked tokProgV.raw acc0W.raw acc1W.raw acc2S.raw amount decimals
  else if tag == 4 then
    let acc2S ← Geppetto.Safe.checkSigner acc2
    Geppetto.Token.freezeAccount tokProgV.raw acc0W.raw acc1 acc2S.raw
  else if tag == 5 then
    let acc2S ← Geppetto.Safe.checkSigner acc2
    Geppetto.Token.thawAccount tokProgV.raw acc0W.raw acc1 acc2S.raw
  else if tag == 6 then
    let (decimals, _) ← Geppetto.Slice.readU8 payloadPtr payloadLen 0
    Geppetto.Token.requireNoExtensions acc0W.raw Geppetto.Token.MINT_LEN
    Geppetto.Token.initializeMint2 tokProgV.raw acc0W.raw decimals
      (LeanSVM.AccountView.keyPtr acc1) (LeanSVM.AccountView.keyPtr acc2)
  else if tag == 7 then
    let (authType, _) ← Geppetto.Slice.readU8 payloadPtr payloadLen 0
    let acc1S ← Geppetto.Safe.checkSigner acc1
    Geppetto.Token.setAuthority tokProgV.raw acc0W.raw acc1S.raw authType
      (LeanSVM.AccountView.keyPtr acc2)
  else
    Geppetto.fail ProgramError.invalidInstructionData

end GeppettoExamples.MintAndBurn

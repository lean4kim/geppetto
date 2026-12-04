/-
  GeppettoExamples.TokenTransfer
  Mirrors `pinocchio-token` TransferChecked CPI example using `Geppetto.Safe` capability views:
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
  let sourceW  ← Geppetto.Safe.checkWritable source
  let destW    ← Geppetto.Safe.checkWritable dest
  let authSig  ← Geppetto.Safe.checkSigner authority
  let tokProgV ← Geppetto.Safe.checkTokenOr2022Prog tokProg
  Geppetto.AccountView.requireMinDataLen mint Geppetto.Token.MINT_LEN
  let (amount, _) ← Geppetto.Slice.readU64 ix.ptr ix.len 0
  let decimals ← Geppetto.Token.mintDecimals mint
  Geppetto.Safe.tokenTransferChecked tokProgV sourceW mint destW authSig amount decimals

end GeppettoExamples.TokenTransfer

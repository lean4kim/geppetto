/-
  GeppettoExamples.TransferSol
  Mirrors `solana-foundation/program-examples/basics/transfer-sol/pinocchio`:
  tag 0: CPI transfer via `Geppetto.System.transfer` — [payer (W,S), recipient (W), system_program]
  tag 1: Direct lamport transfer from program-owned account — [from (W), recipient (W)]
  Payload: [amount: u64_le]
-/
import Geppetto

namespace GeppettoExamples.TransferSol

open LeanSVM
open Geppetto

def entrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  Geppetto.require (n >= 2) ProgramError.notEnoughAccountKeys
  let fromAcc := Input.firstAccount input
  let toAcc ← LeanSVM.AccountView.nextCursor fromAcc
  Geppetto.AccountView.requireNonDup fromAcc
  Geppetto.AccountView.requireNonDup toAcc
  let rest ← LeanSVM.AccountView.nextCursor toAcc
  let after ← Input.skipAccounts rest (n - 2)
  let ix ← Input.instructionDataAt after
  let progId ← Input.programIdAt after
  let (tag, payloadPtr, payloadLen) ← Geppetto.Entrypoint.splitTag1 ix.ptr ix.len
  let (amount, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  if tag == 0 then
    Geppetto.require (n >= 3) ProgramError.notEnoughAccountKeys
    Geppetto.AccountView.requireNonDup rest
    Geppetto.AccountView.requireSigner fromAcc
    Geppetto.AccountView.requireWritable fromAcc
    Geppetto.AccountView.requireWritable toAcc
    Geppetto.System.checkProgram rest
    Geppetto.System.transfer rest fromAcc toAcc amount
  else if tag == 1 then
    Geppetto.AccountView.requireOwner fromAcc progId
    Geppetto.AccountView.requireWritable fromAcc
    Geppetto.AccountView.requireWritable toAcc
    Geppetto.AccountView.transferLamports fromAcc toAcc amount
  else
    Geppetto.fail ProgramError.invalidInstructionData

end GeppettoExamples.TransferSol

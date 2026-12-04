/-
  Geppetto.Entrypoint
  Pinocchio-style zero-copy entrypoint helpers:
  - Demand-driven / lazy account parsing (`parse0`, `lazyHeader`)
  - 1-byte tag and 8-byte discriminator readers
-/
import LeanSVM
import Geppetto.Error
import Geppetto.Slice
import Geppetto.AccountView

namespace Geppetto.Entrypoint

open LeanSVM

/-- Read 1-byte instruction discriminator and return `(tag, payloadPtr, payloadLen)`. -/
@[inline] def splitTag1 (ixPtr ixLen : UInt64) : SolanaM (UInt8 × Ptr × UInt64) := do
  SolanaM.require (ixLen >= 1) ProgramError.invalidInstructionData
  let tag ← rawLoadU8 ixPtr
  return (tag, ixPtr + 1, ixLen - 1)

/-- Read 8-byte instruction discriminator (`UInt64` LE) and return `(disc, payloadPtr, payloadLen)`. -/
@[inline] def splitTag8 (ixPtr ixLen : UInt64) : SolanaM (UInt64 × Ptr × UInt64) := do
  SolanaM.require (ixLen >= 8) ProgramError.invalidInstructionData
  let disc ← rawLoadU64 ixPtr
  return (disc, ixPtr + 8, ixLen - 8)

/-- Read instruction data `(ixPtr, ixLen, progIdPtr)` without parsing any accounts (lazy entrypoint). -/
@[inline] def lazyHeader (input : Ptr) : SolanaM (UInt64 × Ptr × Ptr × UInt64 × Ptr) := do
  let numAccs ← Input.numAccounts input
  let cursor := Input.firstAccount input
  let (ixSlice, progIdPtr) ← Input.parse0 input
  return (numAccs, cursor, ixSlice.ptr, ixSlice.len, progIdPtr)


/-- Safe-by-default account parser for arbitrary `N` accounts inside a `do` block:
    checks `numAccounts >= N`, walks `nextCursor` sequentially, and enforces `requireNonDup`
    on every parsed account so duplicate-account aliasing cannot be forgotten. -/
syntax "parse_accounts " term " => " "[" ident,+ "]" : doElem

macro_rules
  | `(doElem| parse_accounts $input:term => [$accs,*]) => do
    let elems := accs.getElems
    let nLit := Lean.Syntax.mkNumLit (toString elems.size)
    let mut stmts : Array (Lean.TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| let __numAccs ← LeanSVM.Input.numAccounts $input))
    stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| Geppetto.require (__numAccs >= $nLit) Geppetto.ProgramError.notEnoughAccountKeys))
    for i in [:elems.size] do
      let cur := elems[i]!
      if i == 0 then
        stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| let $cur := LeanSVM.Input.firstAccount $input))
      else
        let prev := elems[i - 1]!
        stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| let $cur ← LeanSVM.AccountView.nextCursor $prev))
    for cur in elems do
      stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| Geppetto.AccountView.requireNonDup $cur))
    `(doElem| do $stmts*)

end Geppetto.Entrypoint

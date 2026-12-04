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

/-- Zero-heap cursor for iterating over dynamic / variable-length `remaining_accounts`. -/
structure AccountCursor where
  ptr       : Ptr
  remaining : UInt64

namespace AccountCursor

/-- Initialize a cursor over all accounts in `input`. -/
@[inline] def fromInput (input : Ptr) : SolanaM AccountCursor := do
  let n ← Input.numAccounts input
  return { ptr := Input.firstAccount input, remaining := n }

/-- Initialize a cursor over `remaining` accounts starting at `nextPtr`
    (typically `← LeanSVM.AccountView.nextCursor lastFixedAcc`). -/
@[inline] def ofRemaining (nextPtr : Ptr) (remaining : UInt64) : AccountCursor :=
  { ptr := nextPtr, remaining := remaining }

/-- Initialize a cursor for the remaining accounts after `lastFixedAcc` when `consumed`
    accounts have already been parsed out of `totalAccounts`. -/
@[inline] def after (lastFixedAcc : AccountView) (totalAccounts consumed : UInt64) :
    SolanaM AccountCursor := do
  SolanaM.require (totalAccounts >= consumed) ProgramError.notEnoughAccountKeys
  let rem := totalAccounts - consumed
  if rem == 0 then
    return { ptr := 0, remaining := 0 }
  else do
    let nextPtr ← LeanSVM.AccountView.nextCursor lastFixedAcc
    return { ptr := nextPtr, remaining := rem }

/-- Advance the cursor by one account, enforcing `requireNonDup` on the returned `AccountView`. -/
@[inline] def next (c : AccountCursor) : SolanaM (AccountView × AccountCursor) := do
  SolanaM.require (c.remaining > 0) ProgramError.notEnoughAccountKeys
  let acc := c.ptr
  Geppetto.AccountView.requireNonDup acc
  let nextPtr ← LeanSVM.AccountView.nextCursor acc
  return (acc, { ptr := nextPtr, remaining := c.remaining - 1 })

/-- Advance the cursor by one account without rejecting duplicate-account markers. -/
@[inline] def nextAllowDup (c : AccountCursor) : SolanaM (AccountView × AccountCursor) := do
  SolanaM.require (c.remaining > 0) ProgramError.notEnoughAccountKeys
  let acc := c.ptr
  let nextPtr ← LeanSVM.AccountView.nextCursor acc
  return (acc, { ptr := nextPtr, remaining := c.remaining - 1 })

private def checkAllNonDupLoop (c : AccountCursor) (fuel : Nat) : SolanaM Unit := do
  if c.remaining == 0 then
    return ()
  else
    match fuel with
    | 0 => Geppetto.fail ProgramError.invalidArgument
    | fuel' + 1 => do
      let (_, c') ← c.next
      checkAllNonDupLoop c' fuel'

/-- Verify `requireNonDup` on every remaining account in `c` (bounded by `maxAccounts`). -/
def checkAllNonDup (c : AccountCursor) (maxAccounts : Nat := 64) : SolanaM Unit :=
  checkAllNonDupLoop c maxAccounts

end AccountCursor

end Geppetto.Entrypoint

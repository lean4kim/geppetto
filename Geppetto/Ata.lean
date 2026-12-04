/-
  Geppetto.Ata
  Pinocchio-style (`pinocchio-associated-token-account`) Associated Token Account CPI helpers.
-/
import LeanSVM
import Geppetto.Error
import Geppetto.Cpi

namespace Geppetto.Ata

open LeanSVM
open LeanSVM.CPI

/-- `Create` (opcode 0) or `CreateIdempotent` (opcode 1) on the Associated Token Account Program.
    Accounts: `[funding, ata, wallet, mint, system_program, token_program]`. -/
@[noinline] def createExec (ataProg funding ata wallet mint sysProg tokProg : AccountView)
    (idempotent : Bool) : SolanaM Unit := do
  -- 40B ix + 96B metas (6*16) + 336B infos (6*56) + 1B data = 473 -> 480B
  let buf ← stackAlloc 480
  let metas := buf + 40
  let infos := buf + 136
  let data  := buf + 472
  storeU8 data 0 (if idempotent then 1 else 0)
  writeMeta metas        funding 1 1
  writeMeta (metas + 16) ata     1 0
  writeMeta (metas + 32) wallet  0 0
  writeMeta (metas + 48) mint    0 0
  writeMeta (metas + 64) sysProg 0 0
  writeMeta (metas + 80) tokProg 0 0
  writeAccountInfo infos         funding
  writeAccountInfo (infos + 56)  ata
  writeAccountInfo (infos + 112) wallet
  writeAccountInfo (infos + 168) mint
  writeAccountInfo (infos + 224) sysProg
  writeAccountInfo (infos + 280) tokProg
  writeInstruction buf (LeanSVM.AccountView.keyPtr ataProg) metas 6 data 1
  Geppetto.Cpi.invoke buf infos 6

@[inline] def create (ataProg funding ata wallet mint sysProg tokProg : AccountView) : SolanaM Unit :=
  createExec ataProg funding ata wallet mint sysProg tokProg false

@[inline] def createIdempotent (ataProg funding ata wallet mint sysProg tokProg : AccountView) :
    SolanaM Unit :=
  createExec ataProg funding ata wallet mint sysProg tokProg true

end Geppetto.Ata

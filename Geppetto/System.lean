/-
  Geppetto.System
  Pinocchio-style (`pinocchio-system`) zero-heap System Program CPI helpers.
-/
import LeanSVM
import Geppetto.Error
import Geppetto.Cpi
import Geppetto.Sysvar

namespace Geppetto.System

open LeanSVM
open LeanSVM.CPI

/-- Standard Agave rent-exempt minimum lamports for `space` bytes (`(space + 128) * 6960`). -/
@[inline] def rentExemptMinimum (space : UInt64) : UInt64 :=
  (space + 128) * 6960

/-- Verify `sysProg` is the real Solana System Program (`11111111111111111111111111111111`). -/
@[inline] def checkProgram (sysProg : AccountView) : SolanaM Unit :=
  LeanSVM.CPI.checkSystemProg sysProg

/-- `SystemProgram::Transfer` (opcode 2) signed by transaction signer `fromAcc`. -/
@[inline] def transfer (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) :
    SolanaM Unit := do
  checkProgram sysProg
  LeanSVM.CPI.systemTransfer sysProg fromAcc toAcc lamports

/-- `SystemProgram::Transfer` (opcode 2) signed by a PDA (`signersPtr`, `signersLen`). -/
@[noinline] def transferSigned (sysProg fromPda toAcc : AccountView) (lamports : UInt64)
    (signersPtr signersLen : UInt64) : SolanaM Unit := do
  checkProgram sysProg
  let buf ← stackAlloc 200
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU32 data 0 2
  storeU64 data 4 lamports
  writeMeta metas        fromPda 1 1
  writeMeta (metas + 16) toAcc   1 0
  writeAccountInfo infos        fromPda
  writeAccountInfo (infos + 56) toAcc
  writeInstruction buf (LeanSVM.AccountView.keyPtr sysProg) metas 2 data 12
  Geppetto.Cpi.invokeSigned buf infos 2 signersPtr signersLen

/-- `SystemProgram::CreateAccount` (opcode 0) for a fresh keypair signer `newAcc`. -/
@[noinline] def createAccount (sysProg payer newAcc : AccountView)
    (lamports space : UInt64) (ownerProgIdPtr : Ptr) : SolanaM Unit := do
  checkProgram sysProg
  -- 40B ix + 32B metas + 112B infos + 52B data = 236 -> 240B
  let buf ← stackAlloc 240
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU32 data 0 0
  storeU64 data 4 lamports
  storeU64 data 12 space
  pubkeyCopy (data + 20) ownerProgIdPtr
  writeMeta metas        payer  1 1
  writeMeta (metas + 16) newAcc 1 1
  writeAccountInfo infos        payer
  writeAccountInfo (infos + 56) newAcc
  writeInstruction buf (LeanSVM.AccountView.keyPtr sysProg) metas 2 data 52
  Geppetto.Cpi.invoke buf infos 2

/-- `SystemProgram::CreateAccount` (opcode 0) signed by PDA `newAcc` (1 CPI; caller must verify `requireEmpty newAcc`). -/
@[noinline] def createAccountSigned (sysProg payer newAcc : AccountView)
    (lamports space : UInt64) (ownerProgIdPtr : Ptr)
    (signersPtr signersLen : UInt64) : SolanaM Unit := do
  checkProgram sysProg
  -- 40B ix + 32B metas + 112B infos + 52B data = 236 -> 240B
  let buf ← stackAlloc 240
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU32 data 0 0
  storeU64 data 4 lamports
  storeU64 data 12 space
  pubkeyCopy (data + 20) ownerProgIdPtr
  writeMeta metas        payer  1 1
  writeMeta (metas + 16) newAcc 1 1
  writeAccountInfo infos        payer
  writeAccountInfo (infos + 56) newAcc
  writeInstruction buf (LeanSVM.AccountView.keyPtr sysProg) metas 2 data 52
  Geppetto.Cpi.invokeSigned buf infos 2 signersPtr signersLen

/-- Rent-exempt PDA creation via `Transfer + Allocate + Assign` (immune to pre-funding griefing),
    computing the required minimum balance from the live `Rent` sysvar. -/
@[noinline] def createPdaAccount (sysProg payer pdaAcc : AccountView)
    (ownerProgIdPtr : Ptr) (space : UInt64)
    (signersPtr signersLen : UInt64) : SolanaM Unit := do
  checkProgram sysProg
  let curLam ← LeanSVM.AccountView.lamports pdaAcc
  let minRent ← Geppetto.Sysvar.Rent.minimumBalance space
  if curLam < minRent then
    transfer sysProg payer pdaAcc (minRent - curLam)
  -- Allocate (opcode 8): 40B ix + 16B meta + 56B info + 12B data = 124 -> 128B
  let buf1 ← stackAlloc 128
  let m1 := buf1 + 40
  let i1 := buf1 + 56
  let d1 := buf1 + 112
  storeU32 d1 0 8
  storeU64 d1 4 space
  writeMeta m1 pdaAcc 1 1
  writeAccountInfo i1 pdaAcc
  writeInstruction buf1 (LeanSVM.AccountView.keyPtr sysProg) m1 1 d1 12
  Geppetto.Cpi.invokeSigned buf1 i1 1 signersPtr signersLen
  -- Assign (opcode 1): 40B ix + 16B meta + 56B info + 36B data = 148 -> 152B
  let buf2 ← stackAlloc 152
  let m2 := buf2 + 40
  let i2 := buf2 + 56
  let d2 := buf2 + 112
  storeU32 d2 0 1
  pubkeyCopy (d2 + 4) ownerProgIdPtr
  writeMeta m2 pdaAcc 1 1
  writeAccountInfo i2 pdaAcc
  writeInstruction buf2 (LeanSVM.AccountView.keyPtr sysProg) m2 1 d2 36
  Geppetto.Cpi.invokeSigned buf2 i2 1 signersPtr signersLen

end Geppetto.System

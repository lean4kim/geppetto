/-
  GeppettoExamples.PdaRentPayer
  Mirrors `solana-foundation/program-examples/basics/pda-rent-payer/pinocchio`:
  Transfers rent lamports from a PDA vault (`seeds = ["rent_vault", bump]`) to a
  recipient account using `Geppetto.System.transferSigned`.
  Accounts: [rent_vault (W), recipient (W), system_program]
  Ix data:  [amount: u64_le, bump: u8] (9 bytes)
-/
import Geppetto

namespace GeppettoExamples.PdaRentPayer

open LeanSVM
open Geppetto

/-- `"rent_vault"` (10 bytes: `"rent_vau"` + `"lt"`). -/
@[inline] def writeVaultSeed (ptr : Ptr) : SolanaM Unit := do
  rawStoreU64 ptr       0x7561765f746e6572 -- "rent_vau"
  rawStoreU16 (ptr + 8) 0x746c             -- "lt"

@[noinline] def verifyRentVaultPda (vaultKeyPtr progIdPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← rawStackAlloc 144
  -- [0..10]: "rent_vault", [10]: bump, [11..32]: marker, [32..64]: outPtr, [64..128]: 4 slices
  writeVaultSeed buf
  rawStoreU8 (buf + 10) bump
  Geppetto.Pda.writePdaMarker (buf + 11)
  let outPtr := buf + 32
  let slices := buf + 64
  Geppetto.Pda.writeShaSlice slices 0 buf 10
  Geppetto.Pda.writeShaSlice slices 1 (buf + 10) 1
  Geppetto.Pda.writeShaSlice slices 2 progIdPtr 32
  Geppetto.Pda.writeShaSlice slices 3 (buf + 11) 21
  let rc ← sha256 slices 4 outPtr
  SolanaM.require (rc == 0) ProgramError.invalidSeeds
  let eq ← pubkeyEq vaultKeyPtr outPtr
  SolanaM.require eq ProgramError.invalidSeeds

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (vault, recipient, sysProg, ix, progId) ←
    Input.parseStrict3 input ProgramError.invalidAccountData
  Geppetto.AccountView.requireWritable vault
  Geppetto.AccountView.requireWritable recipient
  Geppetto.System.checkProgram sysProg
  let (amount, off1) ← Geppetto.Slice.readU64 ix.ptr ix.len 0
  let (bump, _) ← Geppetto.Slice.readU8 ix.ptr ix.len off1
  verifyRentVaultPda (LeanSVM.AccountView.keyPtr vault) progId bump
  let sbuf ← stackAlloc 72
  -- sbuf[0..10] = "rent_vault", sbuf[16..72] = signer seeds
  writeVaultSeed sbuf
  let signersArr ← Geppetto.Cpi.writeSignerSeeds2 (sbuf + 16) sbuf 10 bump
  Geppetto.System.transferSigned sysProg vault recipient amount signersArr 1

end GeppettoExamples.PdaRentPayer

# AGENTS.md — Geppetto Agent Guide & API Cheat Sheet

Geppetto is a zero-heap, Pinocchio-inspired Solana program framework in **Lean 4** compiled to sBPF v3 via `lean-svm`, with formal verification (`Geppetto.Verify`, `solana_vc`) and an optional Anchor flavor (`Geppetto.Anchor`).

---

## 1. Golden Path (Recommended Program Structure)

```lean
import Geppetto
import Geppetto.Anchor

namespace GeppettoExamples.MyProgram
open LeanSVM Geppetto Geppetto.Anchor.Idl

-- 1. Zero-copy account layout (generates SIZE, DISC, off_*, read_*, write_*, ptr_*, idlAccount)
account_struct MyState (@disc (anchor_acc_disc! "MyState")) where
  value     : u64
  authority : pubkey

-- 2. Account validation context (generates validate, idlAccounts, validate_sound)
anchor_accounts UpdateCtx (progId) where
  state     : [@mut, @owner, @size MyState.SIZE, @disc MyState.DISC]
  authority : [@signer, @has_one state MyState.off_authority]

-- 3. Mark handlers @[noinline] to keep stack frames & spills small
@[noinline] def handleUpdate (input progId : Ptr) (payloadPtr payloadLen : UInt64) : SolanaM Unit := do
  let (state, authority, _ix, _) ← Input.parseStrict2 input ProgramError.invalidAccountData
  UpdateCtx.validate state authority progId
  let (v, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  MyState.write_value state v

-- 4. Thin entrypoint dispatch (lazyHeader + splitIx BEFORE per-branch account parsing)
anchor_dispatch entrypoint where
  anchor_ix_disc! "update" => handleUpdate

end GeppettoExamples.MyProgram
```

---

## 2. Fast Feedback Commands

| Goal | Command |
| :--- | :--- |
| Typecheck a single Lean file (~1–2s) | `make check-file FILE=GeppettoExamples/MyProgram.lean` |
| Build a single sBPF `.so` | `make example MODULE=MyProgram OUT=my_program.so` |
| Run a single LiteSVM test | `make test-one NAME=amm` |
| Print `.so` size summary | `make size` |
| Full Lean build + axiom audit (`0 sorryAx`) | `make proofs` |
| Security gate (`0 sorryAx`, `0 raw CPI`, ELF sanity) | `make audit` |
| Export Anchor JSON IDL | `make idl` |
| Run all Rust LiteSVM tests | `make test` |
| Run TypeScript Anchor IDL test | `make test-ts` |
| Run LiteSVM CU & Pinocchio head-to-head bench | `make bench` |
| Scaffold a new program + proof + test | `make new NAME=MyProgram` |

---

## 3. Exact API & Symbol Cheat Sheet

### Macros
- `account_struct <Name> [(@disc <u64>)] where <field> : <u8|u16|u32|u64|pubkey>`
  - Generates `<Name>.SIZE`, `<Name>.DISC`, `<Name>.off_<f>`, `<Name>.read_<f>`, `<Name>.write_<f>`, `<Name>.ptr_<f>` (`abbrev`), `<Name>.idlFields`, `<Name>.idlAccount`.
- `anchor_accounts <Ctx> (progId) where <acc> : [@mut, @signer, @owner, @empty, @size <n>, @disc <d>, @has_one <tgt> <off>, @token_mint <mintAcc>, @token_authority <ownerAcc>, @sysProg, @tokProg]`
  - Generates `<Ctx>.validate`, `<Ctx>.idlAccounts`, and `<Ctx>.validate_sound` (`0 sorryAx`).
- `anchor_ix_disc! "initialize"` / `anchor_acc_disc! "Counter"`
  - Compile-time SHA-256 Anchor discriminators (`UInt64` LE immediate, 0 runtime cost).
- `anchor_dispatch entrypoint where <disc> => <handler>`
  - Generates `def entrypoint (input : Ptr) : SolanaM Unit` using `lazyHeader` + `splitIx`.

### Core Modules
- **`Geppetto.AccountView`**: `requireSigner`, `requireWritable`, `requireOwner`, `requireDataLen`, `requireMinDataLen`, `requireEmpty`, `requireNonDup`, `transferLamports`, `close`.
- **`Geppetto.Entrypoint`**: `lazyHeader`, `splitTag1`, `splitTag8`, `parse_accounts input => [a0, a1, ...]` (safe-by-default cursor parser enforcing `numAccounts >= N` + `requireNonDup` on every slot).
- **`Geppetto.Slice`**: `readU8`, `readU16`, `readU32`, `readU64`, `readPubkeyPtr` (all return `val × nextOffset`).
- **`Geppetto.System`**: `rentExemptMinimum`, `checkProgram`, `transfer`, `transferSigned`, `createAccount`, `createAccountSigned` (1 CPI; require `requireEmpty` first), `createPdaAccount` (3 CPIs; griefing-safe).
- **`Geppetto.Token`**: `TOKEN_ACCOUNT_LEN` (165), `MINT_LEN` (82), `checkProgram`, `checkProgramOr2022`, `accountAmount`, `mintSupply`, `mintDecimals`, `transfer`, `transferChecked`, `transferCheckedSigned`, `mintTo`, `mintToExec`, `burn`, `closeAccountExec`, `initializeAccount3`.
- **`Geppetto.Pda`**: `requirePda2`, `requirePda3`, `writePdaMarker`, `writeShaSlice`.
- **`Geppetto.Sysvar`**: `Clock.slot`, `Clock.unixTimestamp`.
- **`Geppetto.Math`**: `checkedMul64`, `checkedSub64`, `checkedDiv64`, `mulDiv64`, `isqrt64`, plus `ui64_sub_one_lt`, `ui8_sub_one_lt`, `ui64_add_one_lt` for `decreasing_by`.
- **`Geppetto.Safe`**: Zero-CU capability views (`SignerView`, `WritableView`, `MutSignerView`, `EmptyView`, `SystemProgView`, `TokenProgView`) + capability-enforced CPIs (`systemTransfer`, `createAccountSigned`, `tokenTransferChecked`, `tokenBurn`).
- **`Geppetto.Verify`**: `solana_vc h` (peels leading pure guards in O(1)), `solana_bind h with hm` (steps past known monadic call `hm` in O(1)), `readDataU64_ok_iff`, `writeDataU64_ok_iff`.

---

## 4. Top Lean-to-sBPF Gotchas

1. **No `Nat` in compiled on-chain code:** Use `UInt64` / `UInt32` / `UInt16` / `UInt8`. For `0xffffffff` in bitwise ops, annotate `(0xffffffff : UInt64)`.
2. **Use `pure`, not `return`, inside `if ... then do ... else do ...`:** `return` exits the enclosing function, not the `if` branch.
3. **Mark instruction handlers `@[noinline]`:** Prevents `lean-svm` from inlining all branches into `entrypoint` and blowing up stack frames/spills.
4. **`Input.parseStrictN` returns `LeanSVM.ByteSlice` for `ix`**, not `Ptr`.
5. **Avoid `dsimp` / `rw` on long `SolanaM.bind` chains in proofs:** Use `solana_bind h with hm` and `solana_vc h` to step in O(1) without Lean kernel timeouts.
6. **Loop termination:** Use `Geppetto.Math.ui64_sub_one_lt` / `ui8_sub_one_lt` / `ui64_add_one_lt` in `decreasing_by`.

---

## 5. Example Pattern Index

| Need | Copy From |
| :--- | :--- |
| Minimal logging | `GeppettoExamples/HelloSolana.lean` |
| Pinocchio-style state (`account_struct`) | `GeppettoExamples/Counter.lean` |
| Anchor flavor (`account_struct` + `anchor_accounts` + JSON IDL) | `GeppettoExamples/AnchorCounter.lean` |
| PDA creation + SOL CPI | `GeppettoExamples/PdaRentPayer.lean` |
| SPL Token & Token-2022 `transferChecked` | `GeppettoExamples/TokenTransfer.lean` |
| Clock timelock + PDA-signed Token CPI | `GeppettoExamples/TokenVault.lean` |
| Multi-instruction Escrow (Make / Take / Refund) | `GeppettoExamples/Escrow.lean` |
| Constant-Product AMM (128-bit math + 11 accounts) | `GeppettoExamples/Amm.lean` |
| Security & post-state proofs (`solana_vc`) | `GeppettoExamples/Proofs.lean` |

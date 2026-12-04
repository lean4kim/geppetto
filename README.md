# Geppetto

A zero-dependency, zero-heap, **Pinocchio-inspired** Solana program framework in **Lean 4** compiled to sBPF v3 via [`lean-svm`](https://github.com/aeyakovenko/lean-svm), with built-in formal verification (`Geppetto.Verify`, `solana_vc`), zero-copy state layouts (`account_struct`), verified DeFi math (`Geppetto.Math`), and an optional **Anchor flavor** (`Geppetto.Anchor`).

## Philosophy (Modeled After `anza-xyz/pinocchio`)

- **Zero heap, zero copy:** Direct `AccountView` reads/writes over Agave's raw input buffer — no allocator, no Borsh heap copies.
- **Modular packages:** Core primitives (`Geppetto.{Error, AccountView, Safe, Entrypoint, Slice, Log, Pda, Cpi, Layout, Math}`) separated from protocol CPIs (`Geppetto.System`, `Geppetto.Token`, `Geppetto.Ata`).
- **Zero-CU capability safety (`Geppetto.Safe`):** Private-constructor capability views (`SignerView`, `WritableView`, `MutSignerView`, `EmptyView`, `SystemProgView`, `TokenProgView`, `OwnedView`) make missing signer, writable, empty, or program-ID checks a Lean compile error while erasing to `UInt64` at sBPF codegen time.
- **Explicit, predictable sBPF:** What you write is what compiles — minimal CU consumption and tiny `.so` binaries (`552 B` – `16.9 KB`).
- **Verification-first:** Core checks, readers, writers, and math ship with `SolanaM` specification lemmas and O(1) `solana_vc` / `solana_bind` tactics in `Geppetto.Verify`, enabling `0 sorryAx` security and post-state proofs (`GeppettoExamples/Proofs.lean`).
- **Optional Anchor flavor (`Geppetto.Anchor`):** Variadic `anchor_accounts` (with `@mut`, `@signer`, `@owner`, `@size`, `@disc`, `@has_one`, `@token_mint`, `@token_authority`), kernel-evaluable SHA-256 discriminators (`anchor_ix_disc!`, `anchor_acc_disc!`), `anchor_dispatch`, and JSON IDL export (`Geppetto.Anchor.Idl`) — without losing zero-heap performance.

## Modules

| Module | Pinocchio / Anchor Analog | Purpose |
| :--- | :--- | :--- |
| `Geppetto.Error` | `ProgramError` | Standard Solana error codes + `custom` |
| `Geppetto.AccountView` | `AccountView` | `requireSigner`, `requireWritable`, `requireOwner`, `requireDataLen`, `requireEmpty`, `transferLamports`, `close` |
| `Geppetto.Safe` | Type-state capability views | Zero-CU `SignerView`, `WritableView`, `MutSignerView`, `EmptyView`, `SystemProgView`, `TokenProgView`, `OwnedView` + capability-enforced CPIs |
| `Geppetto.Entrypoint` | `program_entrypoint!` / `lazy` | `lazyHeader`, `splitTag1`, `splitTag8`, variadic `parse_accounts` macro |
| `Geppetto.Slice` | Zero-copy slices | Bounds-checked `readU8`/`U16`/`U32`/`U64`/`PubkeyPtr`, `copyBytes`, `zeroBytes` |
| `Geppetto.Layout` | Zero-copy `#[account]` | `account_struct` macro generating `SIZE`, `DISC`, `off_*`, typed `read_*`/`write_*`, `ptr_*`, and `idlAccount` |
| `Geppetto.Math` | Checked / 128-bit DeFi math | `checkedMul64`, `checkedSub64`, `checkedDiv64`, `mulDiv64`, `isqrt64` + `mulDiv64_spec`, `div128Loop_spec`, `amm_swap_preserves_k` |
| `Geppetto.Pda` | `create_program_address` | Zero-heap SHA-256 PDA verification (`requirePda2`, `requirePda3`) |
| `Geppetto.Cpi` | `invoke` / `invoke_signed` | `SignerSeed` builders + `sysInvokeSignedC` wrappers |
| `Geppetto.System` | `pinocchio-system` | `createAccount`, `createAccountSigned`, `transfer`, `transferSigned`, `createPdaAccount` |
| `Geppetto.Token` | `pinocchio-token` | Zero-copy SPL Token & Token-2022 readers + `transfer`, `transferChecked`, `transferCheckedSigned`, `mintToExec`, `burn`, `closeAccountExec`, `initializeAccount3` |
| `Geppetto.Ata` | `pinocchio-associated-token-account` | `create`, `createIdempotent` |
| `Geppetto.Sysvar` | `Sysvar` (`Clock`) | `Clock.slot`, `Clock.unixTimestamp` |
| `Geppetto.Log` | `pinocchio-log` | `msg`, `log64`, `computeUnits`, `setReturnData` |
| `Geppetto.Verify` | *(Lean 4)* | `PureM`, `readDataU64_ok_iff`, `writeDataU64_ok_iff`, `require*_ok_iff`, `solana_vc` & `solana_bind` tactics |
| `Geppetto.Anchor` | *(Optional Anchor flavor)* | `anchor_accounts`, `anchor_dispatch`, `anchor_ix_disc!`, `anchor_acc_disc!`, JSON IDL export (`Geppetto.Anchor.Idl`) |

## Head-to-Head Highlights (LiteSVM, sBPF v3)

| Program | Instruction | Pinocchio `.so` | Geppetto `.so` | Pinocchio CUs | Geppetto CUs |
| :--- | :--- | ---: | ---: | ---: | ---: |
| `HelloSolana` | `log` | 3,176 B | **552 B** | 107 | **105** |
| `Counter` | `increment` | 4,800 B | **2,168 B** | 97 | **95** |
| `TransferSol` | `transfer_cpi` | 5,864 B | **2,424 B** | 1,388 | **1,267** |
| `Amm` | `initialize` | 33,272 B | **16,904 B** | 3,094 | **1,878** |
| `Amm` | `deposit` | 33,272 B | **16,904 B** | 4,453 | 4,567 |
| `Amm` | `swap` | 33,272 B | **16,904 B** | 3,269 | **3,060** |
| `Amm` | `withdraw` | 33,272 B | **16,904 B** | 4,496 | **4,341** |

See [BENCHMARKS.md](BENCHMARKS.md) for the full table across all 13 examples.

## Fast Local Dev Loop

```sh
make check    # Incremental Lean typecheck + proof check
make build    # Compile all 13 example sBPF v3 .so binaries to build/
make example MODULE=Counter OUT=counter.so  # Fast single-example sBPF build
make test       # Run all 14 LiteSVM integration tests (including Token-2022 & AMM)
make test-ts    # Run @coral-xyz/anchor BorshCoder TypeScript IDL client test in LiteSVM
make diff-fuzz  # Run randomized AMM differential fuzzing vs Pinocchio in LiteSVM
make audit      # Run full audit (42 theorems, 0 sorryAx/forbidden axioms, stack frame < 3800 B)
make proofs     # Run Lean axiom audit (42 theorems, 0 sorryAx)
make idl      # Export Anchor JSON IDL -> idl/anchor_counter.json
make bench    # Run LiteSVM CU & binary-size benchmarks -> BENCHMARKS.md
make new NAME=MyProgram  # Scaffold a new Geppetto program
```

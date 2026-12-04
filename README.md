# Geppetto

A zero-dependency, zero-heap, **Pinocchio-inspired** Solana program framework in **Lean 4** compiled to sBPF v3 via [`lean-svm`](https://github.com/aeyakovenko/lean-svm), with built-in formal verification (`Geppetto.Verify`) and an optional **Anchor flavor** (`Geppetto.Anchor`).

## Philosophy (Modeled After `anza-xyz/pinocchio`)

- **Zero heap, zero copy:** Direct `AccountView` reads/writes over Agave's raw input buffer — no allocator, no Borsh heap copies.
- **Modular packages:** Core primitives (`Geppetto.{Error, AccountView, Entrypoint, Slice, Log, Pda, Cpi}`) separated from protocol CPIs (`Geppetto.System`, `Geppetto.Token`, `Geppetto.Ata`).
- **Explicit, predictable sBPF:** What you write is what compiles — minimal CU consumption and tiny `.so` binaries (`680 B` – `11.9 KB`).
- **Verification-first:** Core checks and readers ship with `LeanSVM.Verify` (`SolanaM`) specification lemmas in `Geppetto.Verify`, enabling `0 sorryAx` security proofs (`GeppettoExamples/Proofs.lean`).
- **Optional Anchor flavor (`Geppetto.Anchor`):** 8-byte discriminators, `has_one`, and account constraints that desugar directly to Geppetto's Pinocchio core without losing zero-heap performance.

## Modules

| Module | Pinocchio Analog | Purpose |
| :--- | :--- | :--- |
| `Geppetto.Error` | `ProgramError` | Standard Solana error codes + `custom` |
| `Geppetto.AccountView` | `AccountView` | `requireSigner`, `requireWritable`, `requireOwner`, `requireDataLen`, `transferLamports`, `close` |
| `Geppetto.Entrypoint` | `program_entrypoint!` / `lazy` | `lazyHeader`, `splitTag1`, `splitTag8` |
| `Geppetto.Slice` | Zero-copy slices | Bounds-checked `readU8`/`U16`/`U32`/`U64`/`PubkeyPtr`, `copyBytes`, `zeroBytes` |
| `Geppetto.Pda` | `create_program_address` | Zero-heap SHA-256 PDA verification (`requirePda2`, `requirePda3`) |
| `Geppetto.Cpi` | `invoke` / `invoke_signed` | `SignerSeed` builders + `sysInvokeSignedC` wrappers |
| `Geppetto.System` | `pinocchio-system` | `createAccount`, `transfer`, `transferSigned`, `createPdaAccount` |
| `Geppetto.Token` | `pinocchio-token` | Zero-copy `Mint`/`TokenAccount` readers + `transfer`, `transferChecked`, `transferCheckedSigned`, `closeAccountExec`, `initializeAccount3` |
| `Geppetto.Ata` | `pinocchio-associated-token-account` | `create`, `createIdempotent` |
| `Geppetto.Sysvar` | `Sysvar` (`Clock`) | `Clock.slot`, `Clock.unixTimestamp` |
| `Geppetto.Log` | `pinocchio-log` | `msg`, `log64`, `computeUnits`, `setReturnData` |
| `Geppetto.Verify` | *(Lean 4)* | `PureM`, `slice_readU*`, `require*_ok_iff`, `transferLamports_spec`, `close_*` |
| `Geppetto.Anchor` | *(Optional Anchor flavor)* | Declarative macros, 8-byte discriminators, JSON IDL export (`Geppetto.Anchor.Idl`) |

## Fast Local Dev Loop

```sh
make check    # Incremental Lean typecheck + proof check
make build    # Compile all 12 example sBPF v3 .so binaries to build/
make example MODULE=Counter OUT=counter.so  # Fast single-example sBPF build
make test     # Run all 12 LiteSVM integration tests
make proofs   # Run Lean axiom audit (0 sorryAx)
make idl      # Export Anchor JSON IDL -> idl/anchor_counter.json
make bench    # Run LiteSVM CU & binary-size benchmarks -> BENCHMARKS.md
make new NAME=MyProgram  # Scaffold a new Geppetto program
```

See [BENCHMARKS.md](BENCHMARKS.md) for measured CU and `.so` binary sizes across all 10 examples.

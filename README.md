# Geppetto

A zero-dependency, zero-heap, Pinocchio-inspired Solana program framework in **Lean 4** compiled to sBPF v3 via [`lean-svm`](https://github.com/aeyakovenko/lean-svm), with built-in formal verification.

## Philosophy (Modeled After `anza-xyz/pinocchio`)

- **Zero heap, zero copy:** Direct `AccountView` reads/writes over Agave's raw input buffer — no allocator, no Borsh heap copies.
- **Modular crates/packages:** Core primitives (`Geppetto.Core`) separated from protocol helpers (`Geppetto.System`, `Geppetto.Token`, `Geppetto.Ata`, `Geppetto.Log`, `Geppetto.Pda`).
- **Explicit, predictable sBPF:** What you write is what compiles — minimal CU consumption and tiny `.so` binaries.
- **Verification-first:** Every helper (`requireSigner`, `requireOwner`, `requireWritable`, zero-copy struct views, typed CPIs) ships with `LeanSVM.Verify` (`SolanaM`) specification lemmas so program proofs compose cleanly.
- **Optional Anchor flavor (later phase):** A declarative macro frontend (`Geppetto.Anchor`) that desugars directly to `Geppetto` core primitives and emits Anchor/Codama JSON IDLs.

## Quick Start

```sh
make check   # Fast Lean typecheck + proof check
make build   # Compile example sBPF v3 .so binaries
make test    # Run LiteSVM Rust test suite
make bench   # Run CU & binary-size benchmarks
```

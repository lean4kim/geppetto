# Geppetto Benchmarks (LiteSVM, sBPF v3)

Measured directly on compiled sBPF v3 `.so` binaries in `LiteSVM` (`0` heap allocations across every program).

## 1. Geppetto Examples (Measured in LiteSVM)

| Example | Instruction | ELF `.so` Size (bytes) | Compute Units (CUs) |
| :--- | :--- | ---: | ---: |
| `HelloSolana` | `entrypoint` | 680 | 109 |
| `CheckingAccounts` | `check` | 1336 | 155 |
| `Counter` | `initialize` | 2360 | 88 |
| `Counter` | `increment` | 2360 | 99 |
| `Counter` | `decrement` | 2360 | 99 |
| `CloseAccount` | `close` | 1752 | 486 |
| `CreateAccount` | `create (System CPI)` | 2056 | 1276 |
| `TransferSol` | `transfer_cpi` | 2424 | 1267 |
| `TransferSol` | `transfer_direct` | 2424 | 83 |
| `PdaRentPayer` | `pay_rent (PDA CPI)` | 2760 | 1480 |
| `TokenTransfer` | `transfer_checked` | 2744 | 1358 |
| `Escrow` | `make (PDA + Token CPI)` | 11960 | 5432 |
| `Escrow` | `take (2x Token + 2x Close)` | 11960 | 5105 |
| `Escrow` | `refund (Token + 2x Close)` | 11960 | 3747 |
| `AnchorCounter` | `initialize (8B disc)` | 2584 | 93 |
| `AnchorCounter` | `increment (8B disc)` | 2584 | 104 |
| `TokenVault` | `init_lock (PDA create)` | 7152 | 3945 |
| `TokenVault` | `withdraw (Clock + PDA Token)` | 7152 | 1942 |
| `MintAndBurn` | `mint_to` | 3144 | 1323 |
| `MintAndBurn` | `burn` | 3144 | 1318 |

## 2. Same-Machine Head-to-Head: Rust Pinocchio vs. Geppetto (Measured in LiteSVM)

| Program | Instruction | Pinocchio `.so` | Geppetto `.so` | Pinocchio CUs | Geppetto CUs |
| :--- | :--- | ---: | ---: | ---: | ---: |
| `HelloSolana` | `log` | 3176 B | 680 B | 107 | 109 |
| `Counter` | `initialize` | 4800 B | 2360 B | 90 | 88 |
| `Counter` | `increment` | 4800 B | 2360 B | 97 | 99 |
| `Counter` | `decrement` | 4800 B | 2360 B | 95 | 99 |
| `TransferSol` | `transfer_cpi` | 5864 B | 2424 B | 1388 | 1267 |

## 3. Geppetto vs. Published Rust Pinocchio & Native/Anchor Baselines

> Published baselines are from `anza-xyz/pinocchio` (`solana-cu-bench` / Mollusk) and Solana Accelerate benchmarks.

| Benchmark | Native (`solana-program`) | Anchor (Rust) | Pinocchio (Rust) | **Geppetto (Lean 4, Measured)** |
| :--- | :---: | :---: | :---: | :---: |
| Log static string (`HelloSolana`) | ~892 CUs | ~649 CUs | ~171 CUs | **109 CUs** (`680 B` `.so`) |
| System Transfer CPI | ~2,495 CUs | — | ~1,238 CUs | **1,267 CUs** (`2,424 B` `.so`) |
| State read/write (`Counter`) | ~787+ CUs (baseline) | — | ~79–127 CUs (parse) | **88–99 CUs** (`2,360 B` `.so`) |
| Typical ELF `.so` size | ~66+ KB | heavier | ~16 KB | **0.68 – 2.76 KB** (`11.96 KB` full `Escrow`) |

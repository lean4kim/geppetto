# Geppetto Benchmarks (LiteSVM, sBPF v3)

Measured directly on compiled sBPF v3 `.so` binaries in `LiteSVM` (`0` heap allocations across every program).

## 1. Geppetto Examples (Measured in LiteSVM)

| Example | Instruction | ELF `.so` Size (bytes) | Compute Units (CUs) |
| :--- | :--- | ---: | ---: |
| `HelloSolana` | `entrypoint` | 552 | 105 |
| `CheckingAccounts` | `check` | 1336 | 155 |
| `Counter` | `initialize` | 2168 | 91 |
| `Counter` | `increment` | 2168 | 95 |
| `Counter` | `decrement` | 2168 | 95 |
| `CloseAccount` | `close` | 1832 | 169 |
| `CreateAccount` | `create (System CPI)` | 2056 | 1276 |
| `TransferSol` | `transfer_cpi` | 2424 | 1267 |
| `TransferSol` | `transfer_direct` | 2424 | 83 |
| `PdaRentPayer` | `pay_rent (PDA CPI)` | 2760 | 1480 |
| `TokenTransfer` | `transfer_checked` | 2744 | 1358 |
| `Escrow` | `make (PDA + Token CPI)` | 12040 | 5432 |
| `Escrow` | `take (2x Token + 2x Close)` | 12040 | 4553 |
| `Escrow` | `refund (Token + 2x Close)` | 12040 | 3195 |
| `AnchorCounter` | `initialize (8B disc)` | 2544 | 91 |
| `AnchorCounter` | `increment (8B disc)` | 2544 | 104 |
| `TokenVault` | `init_lock (PDA create)` | 7152 | 3945 |
| `TokenVault` | `withdraw (Clock + PDA Token)` | 7152 | 1942 |
| `MintAndBurn` | `mint_to` | 3144 | 1323 |
| `MintAndBurn` | `burn` | 3144 | 1318 |
| `Amm` | `initialize` | 18264 | 4197 |
| `Amm` | `deposit` | 18264 | 4593 |
| `Amm` | `swap` | 18264 | 3060 |
| `Amm` | `withdraw` | 18264 | 4362 |

## 2. Same-Machine Head-to-Head: Rust Pinocchio vs. Geppetto (Measured in LiteSVM)

| Program | Instruction | Pinocchio `.so` | Geppetto `.so` | Pinocchio CUs | Geppetto CUs |
| :--- | :--- | ---: | ---: | ---: | ---: |
| `HelloSolana` | `log` | 3176 B | 552 B | 107 | 105 |
| `Counter` | `initialize` | 4800 B | 2168 B | 90 | 91 |
| `Counter` | `increment` | 4800 B | 2168 B | 97 | 95 |
| `Counter` | `decrement` | 4800 B | 2168 B | 95 | 95 |
| `TransferSol` | `transfer_cpi` | 5864 B | 2424 B | 1388 | 1267 |
| `Amm` | `initialize` | 33272 B | 18264 B | 3094 | 4197 |
| `Amm` | `deposit` | 33272 B | 18264 B | 4453 | 4593 |
| `Amm` | `swap` | 33272 B | 18264 B | 3269 | 3060 |
| `Amm` | `withdraw` | 33272 B | 18264 B | 4496 | 4362 |

## 3. Geppetto vs. Published Rust Pinocchio & Native/Anchor Baselines

> Published baselines are from `anza-xyz/pinocchio` (`solana-cu-bench` / Mollusk) and Solana Accelerate benchmarks.

| Benchmark | Native (`solana-program`) | Anchor (Rust) | Pinocchio (Rust) | **Geppetto (Lean 4, Measured)** |
| :--- | :---: | :---: | :---: | :---: |
| Log static string (`HelloSolana`) | ~892 CUs | ~649 CUs | ~171 CUs | **105 CUs** (`552 B` `.so`) |
| System Transfer CPI | ~2,495 CUs | — | ~1,238 CUs | **1,267 CUs** (`2,424 B` `.so`) |
| State read/write (`Counter`) | ~787+ CUs (baseline) | — | ~79–127 CUs (parse) | **91–95 CUs** (`2,168 B` `.so`) |
| Typical ELF `.so` size | ~66+ KB | heavier | ~16 KB | **0.55 – 2.76 KB** (`12.04 KB` full `Escrow`) |

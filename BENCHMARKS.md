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
| `CloseAccount` | `close` | 2048 | 176 |
| `CreateAccount` | `create (System CPI)` | 2160 | 1299 |
| `TransferSol` | `transfer_cpi` | 2664 | 1280 |
| `TransferSol` | `transfer_direct` | 2664 | 90 |
| `PdaRentPayer` | `pay_rent (PDA CPI)` | 2840 | 1500 |
| `TokenTransfer` | `transfer_checked` | 2928 | 1403 |
| `Escrow` | `make (PDA + Token CPI)` | 14648 | 5662 |
| `Escrow` | `take (2x Token + 2x Close)` | 14648 | 4925 |
| `Escrow` | `refund (Token + 2x Close)` | 14648 | 3401 |
| `AnchorCounter` | `initialize (8B disc)` | 2680 | 93 |
| `AnchorCounter` | `increment (8B disc)` | 2680 | 110 |
| `TokenVault` | `init_lock (PDA create)` | 8144 | 3987 |
| `TokenVault` | `withdraw (Clock + PDA Token)` | 8144 | 2005 |
| `MintAndBurn` | `mint_to` | 3376 | 1371 |
| `MintAndBurn` | `burn` | 3376 | 1360 |
| `Amm` | `initialize` | 20496 | 2220 |
| `Amm` | `deposit` | 20496 | 4782 |
| `Amm` | `swap` | 20496 | 3169 |
| `Amm` | `withdraw` | 20496 | 4517 |

## 2. Same-Machine Head-to-Head: Rust Pinocchio vs. Geppetto (Measured in LiteSVM)

| Program | Instruction | Pinocchio `.so` | Geppetto `.so` | Pinocchio CUs | Geppetto CUs |
| :--- | :--- | ---: | ---: | ---: | ---: |
| `HelloSolana` | `log` | 3176 B | 552 B | 107 | 105 |
| `Counter` | `initialize` | 4800 B | 2168 B | 90 | 91 |
| `Counter` | `increment` | 4800 B | 2168 B | 97 | 95 |
| `Counter` | `decrement` | 4800 B | 2168 B | 95 | 95 |
| `TransferSol` | `transfer_cpi` | 5864 B | 2664 B | 1388 | 1280 |
| `Amm` | `initialize` | 33272 B | 20496 B | 3094 | 2220 |
| `Amm` | `deposit` | 33272 B | 20496 B | 4452 | 4782 |
| `Amm` | `swap` | 33272 B | 20496 B | 3268 | 3169 |
| `Amm` | `withdraw` | 33272 B | 20496 B | 4494 | 4517 |

## 3. Geppetto vs. Published Rust Pinocchio & Native/Anchor Baselines

> Published baselines are from `anza-xyz/pinocchio` (`solana-cu-bench` / Mollusk) and Solana Accelerate benchmarks.

| Benchmark | Native (`solana-program`) | Anchor (Rust) | Pinocchio (Rust) | **Geppetto (Lean 4, Measured)** |
| :--- | :---: | :---: | :---: | :---: |
| Log static string (`HelloSolana`) | ~892 CUs | ~649 CUs | ~171 CUs | **105 CUs** (`552 B` `.so`) |
| System Transfer CPI | ~2,495 CUs | — | ~1,238 CUs | **1,267 CUs** (`2,424 B` `.so`) |
| State read/write (`Counter`) | ~787+ CUs (baseline) | — | ~79–127 CUs (parse) | **91–95 CUs** (`2,168 B` `.so`) |
| Typical ELF `.so` size | ~66+ KB | heavier | ~16 KB | **0.55 – 2.76 KB** (`12.04 KB` full `Escrow`) |

# Geppetto Benchmarks (LiteSVM, sBPF v3)

Measured directly on compiled sBPF v3 `.so` binaries in `LiteSVM` (`0` heap allocations across every program).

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

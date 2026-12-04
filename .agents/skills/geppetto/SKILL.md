---
name: geppetto
description: Build, optimize, test, and formally verify zero-heap Solana sBPF programs in Lean 4 using the Geppetto framework (`account_struct`, `anchor_accounts`, `anchor_dispatch`, `Geppetto.Math`, and `solana_vc` proofs). Use whenever authoring, porting, debugging, or proving a Geppetto Solana program.
---

# Geppetto Skill

## Workflow

1. **Scaffold or pick a template**
   - New program: `make new NAME=MyProgram`
   - Fast single-file typecheck (~1–2s): `make check-file FILE=GeppettoExamples/MyProgram.lean`
   - Single sBPF binary build: `make example MODULE=MyProgram OUT=my_program.so`
   - Single LiteSVM test: `make test-one NAME=my_program`
   - Full proof & security audit (`0 sorryAx`, 0 raw CPIs): `make audit`

2. **Program Design Rules (Zero-Heap, Minimal CUs)**
   - Define account state once with `account_struct <Name> [(@disc (anchor_acc_disc! "<Name>"))] where ...` (types: `u8`, `u16`, `u32`, `u64`, `pubkey`).
   - Define account validation contexts with `anchor_accounts <Ctx> (progId) where ...`:
     - Valid attributes: `@mut`, `@signer`, `@owner`, `@empty`, `@size <n>`, `@disc <u64>`, `@has_one <acc> <off>`, `@token_mint <mintAcc>`, `@token_authority <ownerAcc>`, `@sysProg`, `@tokProg`.
     - Auto-generates `<Ctx>.validate`, `<Ctx>.idlAccounts`, and `<Ctx>.validate_sound` (`0 sorryAx`).
   - Mark every instruction handler `@[noinline]` to prevent stack/spill blowup in `entrypoint`.
   - Use `anchor_dispatch entrypoint where anchor_ix_disc! "<name>" => <handler>` so `lazyHeader` + `splitIx` runs *before* per-instruction account parsing.
   - For `N > 8` accounts, use `parse_accounts input => [a0, a1, ...]` (checks `numAccounts >= N` and `requireNonDup` on every slot).
   - Prefer `Geppetto.Safe` capability views (`checkSigner`, `checkWritable`, `checkEmpty`, `checkSystemProg`, `checkTokenOr2022Prog`) for 0-CU compile-time safety.
   - For PDA creation on an account verified with `requireEmpty`, prefer 1-CPI `Geppetto.System.createAccountSigned`; if pre-funding griefing is possible, use 3-CPI `Geppetto.System.createPdaAccount`.

3. **Lean-to-sBPF Gotchas**
   - Never use `Nat` in compiled on-chain code; use `UInt64` / `UInt32` / `UInt16` / `UInt8`.
   - Annotate `0xffffffff` as `(0xffffffff : UInt64)` in bitwise expressions.
   - Use `pure`, not `return`, inside `if ... then do ... else do ...` expressions.
   - `Input.parseStrictN` returns `LeanSVM.ByteSlice` for `ix` (not `Ptr`).
   - For `UInt64` / `UInt8` recursive loops, use `Geppetto.Math.ui64_sub_one_lt`, `ui8_sub_one_lt`, or `ui64_add_one_lt` in `decreasing_by`.

4. **Formal Verification Pattern (`0 sorryAx`)**
   - Never `dsimp` or `rw` across long `SolanaM.bind` chains (causes kernel timeouts).
   - Instead, pass `Input.parseStrict*`, `Slice.read*`, `Clock.unixTimestamp`, or `nextCursor` results as hypotheses and step in O(1):
     ```lean
     unfold MyProgram.handleFoo at h
     solana_bind h with hParse
     solana_vc h        -- peels requireSigner, requireWritable, requireOwner, requireDataLen,
                        -- requireEmpty, requireMinDataLen, requireNonDup, checkProgram*, require
     ```
   - Use `Geppetto.Verify.readDataU64_ok_iff` and `writeDataU64_ok_iff` for exact post-state transition proofs.
   - Register every new theorem in `scripts/Axioms.lean` and run `make proofs`.

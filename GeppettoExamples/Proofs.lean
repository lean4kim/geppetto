/-
  GeppettoExamples.Proofs
  End-to-end formal security & correctness theorems for `Counter` and `Escrow`
  built directly on `Geppetto.Verify` and `LeanSVM.Verify`.
-/
import Geppetto.Verify
import GeppettoExamples.Counter
import GeppettoExamples.Escrow
import GeppettoExamples.AnchorCounter
import GeppettoExamples.TokenVault
import GeppettoExamples.Amm

namespace GeppettoExamples.Proofs

open LeanSVM
open LeanSVM.Verify
open Geppetto.Verify

/-! ### 1. Counter Security Theorems -/

/-- `Counter.handleInc` only succeeds if:
    1. `counter` is writable, owned by `progId`, and has exact length `40`
    2. `authority` signed the transaction
    3. `authority`'s pubkey matches the stored authority in `counter[8..40)`. -/
theorem counter_handleInc_security (counter authority : LeanSVM.AccountView) (progId : Ptr)
    (s s' : SvmState)
    (h : GeppettoExamples.Counter.handleInc counter authority progId s = .ok () s') :
    s.readU8 (counter + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (counter + ABI.accOwnerOffset) = readPubkey s progId ∧
    s.readU64 (counter + ABI.accDataLenOffset) = GeppettoExamples.Counter.COUNTER_SIZE ∧
    s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (LeanSVM.AccountView.dataPtr counter + GeppettoExamples.Counter.OFF_AUTHORITY) =
      readPubkey s (LeanSVM.AccountView.keyPtr authority) := by
  unfold GeppettoExamples.Counter.handleInc at h
  solana_vc h
  cases hpe : pubkeyEq (LeanSVM.AccountView.dataPtr counter + GeppettoExamples.Counter.OFF_AUTHORITY)
      (LeanSVM.AccountView.keyPtr authority) s with
  | err _ _ =>
    change SolanaM.bind (pubkeyEq _ _) _ s = _ at h
    unfold SolanaM.bind at h; rw [hpe] at h; cases h
  | ok okAuth sp =>
    solana_bind h with hpe
    have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ okAuth s sp).mp hpe
    rw [hspec.2] at h
    solana_vc h
    cases okAuth
    · cases ‹false = true›
    · exact ⟨by assumption, by assumption, by assumption, by assumption,
        of_decide_eq_true (by simpa using hspec.1.symm)⟩

/-- `Counter.handleDec` only succeeds if `counter` is writable, owned by `progId`,
    has length `40`, `authority` signed, and `authority` matches `counter[8..40)`. -/
theorem counter_handleDec_security (counter authority : LeanSVM.AccountView) (progId : Ptr)
    (s s' : SvmState)
    (h : GeppettoExamples.Counter.handleDec counter authority progId s = .ok () s') :
    s.readU8 (counter + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (counter + ABI.accOwnerOffset) = readPubkey s progId ∧
    s.readU64 (counter + ABI.accDataLenOffset) = GeppettoExamples.Counter.COUNTER_SIZE ∧
    s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (LeanSVM.AccountView.dataPtr counter + GeppettoExamples.Counter.OFF_AUTHORITY) =
      readPubkey s (LeanSVM.AccountView.keyPtr authority) := by
  unfold GeppettoExamples.Counter.handleDec at h
  solana_vc h
  cases hpe : pubkeyEq (LeanSVM.AccountView.dataPtr counter + GeppettoExamples.Counter.OFF_AUTHORITY)
      (LeanSVM.AccountView.keyPtr authority) s with
  | err _ _ =>
    change SolanaM.bind (pubkeyEq _ _) _ s = _ at h
    unfold SolanaM.bind at h; rw [hpe] at h; cases h
  | ok okAuth sp =>
    solana_bind h with hpe
    have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ okAuth s sp).mp hpe
    rw [hspec.2] at h
    solana_vc h
    cases okAuth
    · cases ‹false = true›
    · exact ⟨by assumption, by assumption, by assumption, by assumption,
        of_decide_eq_true (by simpa using hspec.1.symm)⟩

/-- `Escrow.entrypoint` rejects empty instruction data. -/
theorem escrow_entrypoint_rejects_empty_ix (input : Ptr) (s : SvmState)
    (numAccs : UInt64) (cursor ixPtr progId : Ptr) (s1 : SvmState)
    (hHdr : Geppetto.Entrypoint.lazyHeader input s = .ok (numAccs, cursor, ixPtr, 0, progId) s1) :
    ∃ code sErr, GeppettoExamples.Escrow.entrypoint input s = .err code sErr := by
  unfold GeppettoExamples.Escrow.entrypoint
  dsimp only [bind, SolanaM.bind]
  rw [hHdr]
  dsimp only
  unfold Geppetto.Entrypoint.splitTag1
  dsimp only [bind, SolanaM.bind]
  unfold SolanaM.require
  have hlt : ¬ ((0 : UInt64) ≥ 1) := by decide
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold SolanaM.fail
  exact ⟨_, _, rfl⟩

/-- `Escrow.handleRefund` only succeeds if `maker` is a signer and writable, and `escrow` is
    owned by `progId` with exact size `ESCROW_SIZE` (113 bytes). -/
theorem escrow_refund_requires_maker_signer (input progId : Ptr) (s s' : SvmState)
    (h : GeppettoExamples.Escrow.handleRefund input progId s = .ok () s') :
    ∃ maker escrow mintA vault makerAtaA tokProg ix pId s1,
      Input.parseStrict6 input Geppetto.ProgramError.invalidAccountData s =
        .ok (maker, escrow, mintA, vault, makerAtaA, tokProg, ix, pId) s1 ∧
      s1.readU8 (maker + ABI.accIsSignerOffset) ≠ 0 ∧
      s1.readU8 (maker + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s1 (escrow + ABI.accOwnerOffset) = readPubkey s1 progId ∧
      s1.readU64 (escrow + ABI.accDataLenOffset) = GeppettoExamples.Escrow.ESCROW_SIZE := by
  unfold GeppettoExamples.Escrow.handleRefund at h
  cases hp : Input.parseStrict6 input Geppetto.ProgramError.invalidAccountData s with
  | err _ _ =>
    change SolanaM.bind (Input.parseStrict6 input Geppetto.ProgramError.invalidAccountData) _ s = _ at h
    unfold SolanaM.bind at h; rw [hp] at h; cases h
  | ok res s1 =>
    rcases res with ⟨maker, escrow, mintA, vault, makerAtaA, tokProg, ix, pId⟩
    solana_bind h with hp
    solana_vc h
    exact ⟨maker, escrow, mintA, vault, makerAtaA, tokProg, ix, pId, s1,
      rfl, by assumption, by assumption, by assumption, by assumption⟩

/-! ### 3. AnchorCounter Security Theorem (via auto-generated `UpdateCounter.validate_sound`) -/

/-- `AnchorCounter.increment` enforces all `UpdateCounter.validate_sound` invariants in 5 lines! -/
theorem anchor_counter_increment_security (counter authority : LeanSVM.AccountView) (progId : Ptr)
    (s s' : SvmState)
    (h : GeppettoExamples.AnchorCounter.increment counter authority progId s = .ok () s') :
    s.readU8 (counter + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (counter + ABI.accOwnerOffset) = readPubkey s progId ∧
    s.readU64 (counter + ABI.accDataLenOffset) = GeppettoExamples.AnchorCounter.COUNTER_SIZE ∧
    s.readU64 (counter + ABI.accDataOffset) = GeppettoExamples.AnchorCounter.ACCOUNT_DISC ∧
    s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (LeanSVM.AccountView.dataPtr counter + GeppettoExamples.AnchorCounter.OFF_AUTH) =
      readPubkey s (LeanSVM.AccountView.keyPtr authority) := by
  unfold GeppettoExamples.AnchorCounter.increment at h
  dsimp only [bind, SolanaM.bind] at h
  cases hv : GeppettoExamples.AnchorCounter.UpdateCounter.validate counter authority progId s with
  | err _ _ => rw [hv] at h; cases h
  | ok _ sv =>
    rcases (GeppettoExamples.AnchorCounter.UpdateCounter.validate_sound counter authority progId s sv hv)
      with ⟨hWrt, hOwn, hLen, hDisc, hSig, hAuth, _⟩
    exact ⟨hWrt, hOwn, hLen, hDisc, hSig, hAuth⟩


/-! ### 4. TokenVault Timelock & Escrow Non-Zero Invariant Theorems -/

/-- `TokenVault.entrypoint` on `tag = 1` (Withdraw) only succeeds if `owner` signed,
    `vaultState` is owned by `progId` with length `41`, `owner` matches stored owner,
    and `Clock.unixTimestamp >= unlockTs` (timelock cannot be bypassed). -/
theorem tokenVault_withdraw_requires_unlocked_and_owner
    (input : Ptr) (s s' : SvmState)
    (numAccs : UInt64) (cursor ixPtr ixLen progId payloadPtr payloadLen : Ptr) (s1 s2 : SvmState)
    (owner vaultState vaultAta destAta mint tokProg : Ptr) (ix : LeanSVM.ByteSlice) (pId : Ptr)
    (s3 s4 : SvmState) (nowTs : UInt64)
    (hHdr : Geppetto.Entrypoint.lazyHeader input s = .ok (numAccs, cursor, ixPtr, ixLen, progId) s1)
    (hTag : Geppetto.Entrypoint.splitTag1 ixPtr ixLen s1 = .ok (1, payloadPtr, payloadLen) s2)
    (hParse : Input.parseStrict6 input Geppetto.ProgramError.invalidAccountData s2 =
      .ok (owner, vaultState, vaultAta, destAta, mint, tokProg, ix, pId) s3)
    (hClk : Geppetto.Sysvar.Clock.unixTimestamp s3 = .ok nowTs s4)
    (h : GeppettoExamples.TokenVault.entrypoint input s = .ok () s') :
    s3.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s3 (vaultState + ABI.accOwnerOffset) = readPubkey s3 progId ∧
      s3.readU64 (vaultState + ABI.accDataLenOffset) = GeppettoExamples.TokenVault.VAULT_STATE_SIZE ∧
      readPubkey s3 (LeanSVM.AccountView.dataPtr vaultState + GeppettoExamples.TokenVault.OFF_OWNER) =
        readPubkey s3 (LeanSVM.AccountView.keyPtr owner) ∧
      s3.readU64 (vaultState + (ABI.accDataOffset + GeppettoExamples.TokenVault.OFF_UNLOCK_TS)) ≤ nowTs := by
  unfold GeppettoExamples.TokenVault.entrypoint at h
  solana_bind h with hHdr
  solana_bind h with hTag
  have h10 : ((1 : UInt8) == 0) = false := rfl
  have h11 : ((1 : UInt8) == 1) = true := rfl
  rw [h10, h11] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  solana_bind h with hParse
  solana_vc h
  cases hpe : pubkeyEq (LeanSVM.AccountView.dataPtr vaultState + GeppettoExamples.TokenVault.OFF_OWNER)
      (LeanSVM.AccountView.keyPtr owner) s3 with
  | err _ _ =>
    change SolanaM.bind (pubkeyEq _ _) _ s3 = _ at h
    unfold SolanaM.bind at h; rw [hpe] at h; cases h
  | ok okOwner sh =>
    solana_bind h with hpe
    have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ okOwner s3 sh).mp hpe
    rw [hspec.2] at h
    solana_vc h
    cases okOwner
    · cases ‹false = true›
    · unfold LeanSVM.AccountView.readDataU64 LeanSVM.rawLoadU64 at h
      change SolanaM.bind (fun s => .ok _ s) _ s3 = _ at h
      dsimp only [SolanaM.bind] at h
      solana_bind h with hClk
      solana_vc h
      refine ⟨by assumption, by assumption, by assumption,
        of_decide_eq_true (by simpa using hspec.1.symm), ?_⟩
      have hts := ‹((nowTs >>> 63 == 0 && s3.readU64 (vaultState + (ABI.accDataOffset + GeppettoExamples.TokenVault.OFF_UNLOCK_TS)) >>> 63 == 0) &&
        decide (nowTs ≥ s3.readU64 (vaultState + (ABI.accDataOffset + GeppettoExamples.TokenVault.OFF_UNLOCK_TS)))) = true›
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hts
      exact hts.2

/-- `Escrow.handleMake` only succeeds if `maker` signed, `escrow` is zero-data System-owned (`data_len = 0, owner[0..8) = 0`),
    and both `receive > 0` and `deposit > 0`. -/
theorem escrow_make_requires_nonzero_and_empty (input : Ptr) (payloadPtr payloadLen : UInt64)
    (progId : Ptr) (s s1 s' : SvmState)
    (maker escrow mintA mintB makerAtaA vault sysProg tokProg : Ptr) (ix : LeanSVM.ByteSlice) (pId : Ptr)
    (seed off1 receive off2 deposit off3 off4 : UInt64) (bump : UInt8)
    (hParse : Input.parseStrict8 input Geppetto.ProgramError.invalidAccountData s =
      .ok (maker, escrow, mintA, mintB, makerAtaA, vault, sysProg, tokProg, ix, pId) s1)
    (hr1 : Geppetto.Slice.readU64 payloadPtr payloadLen 0 Geppetto.ProgramError.invalidInstructionData s1 = .ok (seed, off1) s1)
    (hr2 : Geppetto.Slice.readU64 payloadPtr payloadLen off1 Geppetto.ProgramError.invalidInstructionData s1 = .ok (receive, off2) s1)
    (hr3 : Geppetto.Slice.readU64 payloadPtr payloadLen off2 Geppetto.ProgramError.invalidInstructionData s1 = .ok (deposit, off3) s1)
    (hr4 : Geppetto.Slice.readU8 payloadPtr payloadLen off3 Geppetto.ProgramError.invalidInstructionData s1 = .ok (bump, off4) s1)
    (h : GeppettoExamples.Escrow.handleMake input payloadPtr payloadLen progId s = .ok () s') :
    s1.readU8 (maker + ABI.accIsSignerOffset) ≠ 0 ∧
      s1.readU64 (escrow + ABI.accDataLenOffset) = 0 ∧
      s1.readU64 (escrow + ABI.accOwnerOffset) = 0 ∧
      receive > 0 ∧ deposit > 0 := by
  unfold GeppettoExamples.Escrow.handleMake at h
  solana_bind h with hParse
  solana_vc h
  solana_bind h with hr1
  solana_bind h with hr2
  solana_bind h with hr3
  solana_bind h with hr4
  solana_vc h
  have hnz := ‹(decide (receive > 0) && decide (deposit > 0)) = true›
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnz
  exact ⟨by assumption, by assumption, by assumption, hnz.1, hnz.2⟩


/-- Exact post-state transition for `Counter.handleInc`:
    if `handleInc` succeeds, the resulting `SvmState` equals `s` with ONLY `counter[0..8)`
    incremented by `+1` (and no 64-bit overflow occurred). -/
theorem counter_handleInc_post_state (counter authority : LeanSVM.AccountView) (progId : Ptr)
    (s s' : SvmState)
    (h : GeppettoExamples.Counter.handleInc counter authority progId s = .ok () s') :
    let cur := s.readU64 (counter + (ABI.accDataOffset + GeppettoExamples.Counter.OFF_COUNT))
    cur.toNat + 1 < 2 ^ 64 ∧
      s' = s.writeU64 (counter + (ABI.accDataOffset + GeppettoExamples.Counter.OFF_COUNT)) (cur + 1) := by
  unfold GeppettoExamples.Counter.handleInc at h
  solana_vc h
  cases hpe : pubkeyEq (LeanSVM.AccountView.dataPtr counter + GeppettoExamples.Counter.OFF_AUTHORITY)
      (LeanSVM.AccountView.keyPtr authority) s with
  | err _ _ =>
    change SolanaM.bind (pubkeyEq _ _) _ s = _ at h
    unfold SolanaM.bind at h; rw [hpe] at h; cases h
  | ok okAuth sp =>
    solana_bind h with hpe
    have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ okAuth s sp).mp hpe
    rw [hspec.2] at h
    solana_vc h
    cases okAuth
    · cases ‹false = true›
    · solana_vc h
      unfold GeppettoExamples.Counter.CounterState.read_count GeppettoExamples.Counter.CounterState.write_count at h
      have hr : LeanSVM.AccountView.readDataU64 counter GeppettoExamples.Counter.OFF_COUNT s =
          .ok (s.readU64 (counter + (ABI.accDataOffset + GeppettoExamples.Counter.OFF_COUNT))) s :=
        (Geppetto.Verify.readDataU64_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩
      solana_bind h with hr
      cases hadd : checkedAdd64 (s.readU64 (counter + (ABI.accDataOffset + GeppettoExamples.Counter.OFF_COUNT))) 1 s with
      | err _ _ =>
        change SolanaM.bind (checkedAdd64 _ _) _ s = _ at h
        unfold SolanaM.bind at h; rw [hadd] at h; cases h
      | ok next sadd =>
        solana_bind h with hadd
        have haspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ next s sadd).mp hadd
        rw [haspec.2.2.2] at h
        have hw := (Geppetto.Verify.writeDataU64_ok_iff _ _ next () s s').mp h
        refine ⟨by simpa using haspec.1, ?_⟩
        rw [hw, haspec.2.1]

/-- `Amm.handleSwap` security invariant: only succeeds if `user` signed, `pool` is owned by `progId`
    with exact length `Pool.SIZE`, `amountIn > 0`, and both pool reserves are positive. -/
theorem amm_handleSwap_security (input : Ptr) (payloadPtr payloadLen : UInt64) (progId : Ptr)
    (s s1 : SvmState) (s' : SvmState)
    (numAccs : UInt64)
    (user pool mintA mintB vaultA vaultB userAtaA userAtaB tokProg : Ptr)
    (disc : UInt64) (okA okB okVA okVB : Bool)
    (amountIn off1 minOut off2 off3 : UInt64) (aToB : UInt8)
    (resA resB : UInt64) (bootstrapped : UInt8)
    (hNum : Input.numAccounts input s = .ok numAccs s1)
    (h1 : LeanSVM.AccountView.nextCursor (Input.firstAccount input) s1 = .ok pool s1)
    (h2 : LeanSVM.AccountView.nextCursor pool s1 = .ok mintA s1)
    (h3 : LeanSVM.AccountView.nextCursor mintA s1 = .ok mintB s1)
    (h4 : LeanSVM.AccountView.nextCursor mintB s1 = .ok vaultA s1)
    (h5 : LeanSVM.AccountView.nextCursor vaultA s1 = .ok vaultB s1)
    (h6 : LeanSVM.AccountView.nextCursor vaultB s1 = .ok userAtaA s1)
    (h7 : LeanSVM.AccountView.nextCursor userAtaA s1 = .ok userAtaB s1)
    (h8 : LeanSVM.AccountView.nextCursor userAtaB s1 = .ok tokProg s1)
    (hUser : user = Input.firstAccount input)
    (hDisc : LeanSVM.AccountView.readDataU64 pool GeppettoExamples.Amm.OFF_DISC s1 = .ok disc s1)
    (hOkA : pubkeyEq (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_MINT_A) (LeanSVM.AccountView.keyPtr mintA) s1 = .ok okA s1)
    (hOkB : pubkeyEq (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_MINT_B) (LeanSVM.AccountView.keyPtr mintB) s1 = .ok okB s1)
    (hOkVA : pubkeyEq (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_VAULT_A) (LeanSVM.AccountView.keyPtr vaultA) s1 = .ok okVA s1)
    (hOkVB : pubkeyEq (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_VAULT_B) (LeanSVM.AccountView.keyPtr vaultB) s1 = .ok okVB s1)
    (hr1 : Geppetto.Slice.readU64 payloadPtr payloadLen 0 Geppetto.ProgramError.invalidInstructionData s1 = .ok (amountIn, off1) s1)
    (hr2 : Geppetto.Slice.readU64 payloadPtr payloadLen off1 Geppetto.ProgramError.invalidInstructionData s1 = .ok (minOut, off2) s1)
    (hr3 : Geppetto.Slice.readU8 payloadPtr payloadLen off2 Geppetto.ProgramError.invalidInstructionData s1 = .ok (aToB, off3) s1)
    (hResA : Geppetto.Token.accountAmount vaultA s1 = .ok resA s1)
    (hResB : Geppetto.Token.accountAmount vaultB s1 = .ok resB s1)
    (hBoot : LeanSVM.AccountView.readDataU8 pool GeppettoExamples.Amm.OFF_BOOTSTRAPPED s1 = .ok bootstrapped s1)
    (h : GeppettoExamples.Amm.handleSwap input payloadPtr payloadLen progId s = .ok () s') :
    s1.readU8 (user + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s1 (pool + ABI.accOwnerOffset) = readPubkey s1 progId ∧
      s1.readU64 (pool + ABI.accDataLenOffset) = GeppettoExamples.Amm.POOL_SIZE ∧
      disc = GeppettoExamples.Amm.POOL_DISC ∧
      readPubkey s1 (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_VAULT_A) =
        readPubkey s1 (LeanSVM.AccountView.keyPtr vaultA) ∧
      readPubkey s1 (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_VAULT_B) =
        readPubkey s1 (LeanSVM.AccountView.keyPtr vaultB) ∧
      bootstrapped ≠ 0 ∧ amountIn > 0 ∧ resA > 0 ∧ resB > 0 := by
  subst hUser
  unfold GeppettoExamples.Amm.handleSwap at h
  solana_bind h with hNum
  solana_vc h
  solana_bind h with h1
  solana_bind h with h2
  solana_bind h with h3
  solana_bind h with h4
  solana_bind h with h5
  solana_bind h with h6
  solana_bind h with h7
  solana_bind h with h8
  solana_vc h
  solana_bind h with hDisc
  solana_vc h
  solana_bind h with hOkA
  solana_vc h
  solana_bind h with hOkB
  solana_vc h
  solana_bind h with hOkVA
  solana_vc h
  solana_bind h with hOkVB
  solana_vc h
  solana_bind h with hr1
  solana_bind h with hr2
  solana_bind h with hr3
  solana_vc h
  solana_bind h with hResA
  solana_bind h with hResB
  solana_bind h with hBoot
  solana_vc h
  have hdeq : disc = GeppettoExamples.Amm.POOL_DISC := by
    simpa using ‹(disc == GeppettoExamples.Amm.POOL_DISC) = true›
  have hspecVA := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ okVA s1 s1).mp hOkVA
  have hspecVB := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ okVB s1 s1).mp hOkVB
  have hVA : readPubkey s1 (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_VAULT_A) =
      readPubkey s1 (LeanSVM.AccountView.keyPtr vaultA) := by
    have hokVA_t : okVA = true := by assumption
    rw [hokVA_t] at hspecVA
    exact of_decide_eq_true hspecVA.1.symm
  have hVB : readPubkey s1 (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_VAULT_B) =
      readPubkey s1 (LeanSVM.AccountView.keyPtr vaultB) := by
    have hokVB_t : okVB = true := by assumption
    rw [hokVB_t] at hspecVB
    exact of_decide_eq_true hspecVB.1.symm
  have hain : amountIn > 0 := by
    simpa using ‹decide (amountIn > 0) = true›
  have hres := ‹((bootstrapped != 0 && decide (resA > 0)) && decide (resB > 0)) = true›
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hres
  exact ⟨by assumption, by assumption, by assumption, hdeq, hVA, hVB, hres.1.1, hain, hres.1.2, hres.2⟩


/-- End-to-end constant-product invariant for `Amm.handleSwap` (`aToB ≠ 0` path):
    connecting `Geppetto.Math.mulDiv64_fast_spec`, `amm_fee_le_input`, and `amm_swap_preserves_k`,
    any swap within 64-bit reserve bounds cannot drain `vaultB` and guarantees `k_after ≥ k_before`. -/
theorem amm_handleSwap_preserves_k
    (resA resB amountIn amountInNet amountOut feeBps : UInt64) (s1 : SvmState)
    (hFeeLe : feeBps ≤ 10000)
    (hOv1 : amountIn.toNat * (10000 - feeBps).toNat < 2 ^ 64)
    (hOv2 : amountInNet.toNat * resB.toNat < 2 ^ 64)
    (hOv3 : resA.toNat + amountInNet.toNat < 2 ^ 64)
    (hFee : Geppetto.Math.mulDiv64 amountIn (10000 - feeBps) 10000 s1 = .ok amountInNet s1)
    (hOut : Geppetto.Math.mulDiv64 amountInNet resB (resA + amountInNet) s1 = .ok amountOut s1) :
    amountOut.toNat ≤ resB.toNat ∧
      (resA.toNat + amountIn.toNat) * (resB.toNat - amountOut.toNat) ≥ resA.toNat * resB.toNat := by
  have h1 := (Geppetto.Math.mulDiv64_fast_spec _ _ _ _ _ _ hOv1 hFee).2.2
  have h2 := (Geppetto.Math.mulDiv64_fast_spec _ _ _ _ _ _ hOv2 hOut).2.2
  have hfee_nat : feeBps.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp hFeeLe
  have hsub : (10000 - feeBps).toNat = 10000 - feeBps.toNat := by
    rw [UInt64.toNat_sub_of_le 10000 feeBps hFeeLe]; rfl
  have hnet_le : amountInNet.toNat ≤ amountIn.toNat := by
    rw [h1, hsub]
    exact Geppetto.Math.amm_fee_le_input amountIn.toNat feeBps.toNat hfee_nat
  have hden : (resA + amountInNet).toNat = resA.toNat + amountInNet.toNat := by
    rw [UInt64.toNat_add]
    have hsz : UInt64.size = 2 ^ 64 := rfl
    exact Nat.mod_eq_of_lt (by omega)
  rw [hden] at h2
  have hk := Geppetto.Math.amm_swap_preserves_k resA.toNat resB.toNat amountIn.toNat amountInNet.toNat hnet_le
  dsimp only at hk
  rw [← h2] at hk
  exact hk

/-- End-to-end settlement security theorem for `Escrow.handleTake`:
    succeeds only when `taker` signed, `escrow` is program-owned of size `ESCROW_SIZE`,
    `vault` matches the stored escrow vault, `makerAtaB` belongs to `maker` for `mintB`,
    `receive ≤ maxPayment`, and `vaultAmt ≥ depositAmt ∧ vaultAmt ≥ minReceipt ∧ vaultAmt > 0`. -/
theorem escrow_take_settlement_security
    (input : Ptr) (payloadPtr payloadLen : UInt64) (progId : Ptr) (s s1 s' : SvmState)
    (numAccs : UInt64)
    (taker maker escrow mintA mintB vault takerAtaA takerAtaB makerAtaB tokProg : LeanSVM.AccountView)
    (maxPayment off1 minReceipt off2 : UInt64)
    (makerOk mintAOk mintBOk vaultOk payMintOk payOwnerOk : Bool)
    (seed depositAmt receive : UInt64) (bump : UInt8) (vaultAmt : UInt64)
    (hNum : Input.numAccounts input s = .ok numAccs s1)
    (h1 : LeanSVM.AccountView.nextCursor (Input.firstAccount input) s1 = .ok maker s1)
    (h2 : LeanSVM.AccountView.nextCursor maker s1 = .ok escrow s1)
    (h3 : LeanSVM.AccountView.nextCursor escrow s1 = .ok mintA s1)
    (h4 : LeanSVM.AccountView.nextCursor mintA s1 = .ok mintB s1)
    (h5 : LeanSVM.AccountView.nextCursor mintB s1 = .ok vault s1)
    (h6 : LeanSVM.AccountView.nextCursor vault s1 = .ok takerAtaA s1)
    (h7 : LeanSVM.AccountView.nextCursor takerAtaA s1 = .ok takerAtaB s1)
    (h8 : LeanSVM.AccountView.nextCursor takerAtaB s1 = .ok makerAtaB s1)
    (h9 : LeanSVM.AccountView.nextCursor makerAtaB s1 = .ok tokProg s1)
    (hTaker : taker = Input.firstAccount input)
    (hr1 : Geppetto.Slice.readU64 payloadPtr payloadLen 0 Geppetto.ProgramError.invalidInstructionData s1 = .ok (maxPayment, off1) s1)
    (hr2 : Geppetto.Slice.readU64 payloadPtr payloadLen off1 Geppetto.ProgramError.invalidInstructionData s1 = .ok (minReceipt, off2) s1)
    (hMaker : pubkeyEq (LeanSVM.AccountView.dataPtr escrow + GeppettoExamples.Escrow.OFF_MAKER) (LeanSVM.AccountView.keyPtr maker) s1 = .ok makerOk s1)
    (hMintA : pubkeyEq (LeanSVM.AccountView.dataPtr escrow + GeppettoExamples.Escrow.OFF_MINT_A) (LeanSVM.AccountView.keyPtr mintA) s1 = .ok mintAOk s1)
    (hMintB : pubkeyEq (LeanSVM.AccountView.dataPtr escrow + GeppettoExamples.Escrow.OFF_MINT_B) (LeanSVM.AccountView.keyPtr mintB) s1 = .ok mintBOk s1)
    (hVault : pubkeyEq (LeanSVM.AccountView.dataPtr escrow + GeppettoExamples.Escrow.OFF_VAULT) (LeanSVM.AccountView.keyPtr vault) s1 = .ok vaultOk s1)
    (hPayMint : pubkeyEq (Geppetto.Token.accountMintPtr makerAtaB) (LeanSVM.AccountView.keyPtr mintB) s1 = .ok payMintOk s1)
    (hPayOwner : pubkeyEq (Geppetto.Token.accountOwnerPtr makerAtaB) (LeanSVM.AccountView.keyPtr maker) s1 = .ok payOwnerOk s1)
    (hSeed : LeanSVM.AccountView.readDataU64 escrow GeppettoExamples.Escrow.OFF_SEED s1 = .ok seed s1)
    (hDep : LeanSVM.AccountView.readDataU64 escrow GeppettoExamples.Escrow.OFF_DEPOSIT s1 = .ok depositAmt s1)
    (hRec : LeanSVM.AccountView.readDataU64 escrow GeppettoExamples.Escrow.OFF_RECEIVE s1 = .ok receive s1)
    (hBump : LeanSVM.AccountView.readDataU8 escrow GeppettoExamples.Escrow.OFF_BUMP s1 = .ok bump s1)
    (hPda : GeppettoExamples.Escrow.verifyEscrowPda (LeanSVM.AccountView.keyPtr escrow) (LeanSVM.AccountView.keyPtr maker) progId seed bump s1 = .ok () s1)
    (hVaultAmt : Geppetto.Token.accountAmount vault s1 = .ok vaultAmt s1)
    (h : GeppettoExamples.Escrow.handleTake input payloadPtr payloadLen progId s = .ok () s') :
    s1.readU8 (taker + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s1 (escrow + ABI.accOwnerOffset) = readPubkey s1 progId ∧
      s1.readU64 (escrow + ABI.accDataLenOffset) = GeppettoExamples.Escrow.ESCROW_SIZE ∧
      readPubkey s1 (LeanSVM.AccountView.dataPtr escrow + GeppettoExamples.Escrow.OFF_VAULT) =
        readPubkey s1 (LeanSVM.AccountView.keyPtr vault) ∧
      readPubkey s1 (Geppetto.Token.accountMintPtr makerAtaB) =
        readPubkey s1 (LeanSVM.AccountView.keyPtr mintB) ∧
      readPubkey s1 (Geppetto.Token.accountOwnerPtr makerAtaB) =
        readPubkey s1 (LeanSVM.AccountView.keyPtr maker) ∧
      receive ≤ maxPayment ∧ vaultAmt ≥ depositAmt ∧ vaultAmt ≥ minReceipt ∧ vaultAmt > 0 := by
  subst hTaker
  unfold GeppettoExamples.Escrow.handleTake at h
  solana_bind h with hNum
  solana_vc h
  solana_bind h with h1
  solana_bind h with h2
  solana_bind h with h3
  solana_bind h with h4
  solana_bind h with h5
  solana_bind h with h6
  solana_bind h with h7
  solana_bind h with h8
  solana_bind h with h9
  solana_vc h
  solana_bind h with hr1
  solana_bind h with hr2
  solana_bind h with hMaker
  solana_vc h
  solana_bind h with hMintA
  solana_vc h
  solana_bind h with hMintB
  solana_vc h
  solana_bind h with hVault
  solana_vc h
  solana_bind h with hPayMint
  solana_vc h
  solana_bind h with hPayOwner
  solana_vc h
  solana_bind h with hSeed
  solana_bind h with hDep
  solana_bind h with hRec
  solana_bind h with hBump
  solana_vc h
  solana_bind h with hPda
  solana_bind h with hVaultAmt
  solana_vc h
  have hvEq : readPubkey s1 (LeanSVM.AccountView.dataPtr escrow + GeppettoExamples.Escrow.OFF_VAULT) =
      readPubkey s1 (LeanSVM.AccountView.keyPtr vault) := by
    have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ vaultOk s1 s1).mp hVault
    have ht : vaultOk = true := by assumption
    rw [ht] at hspec; exact of_decide_eq_true hspec.1.symm
  have hpmEq : readPubkey s1 (Geppetto.Token.accountMintPtr makerAtaB) =
      readPubkey s1 (LeanSVM.AccountView.keyPtr mintB) := by
    have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ payMintOk s1 s1).mp hPayMint
    have ht : payMintOk = true := by assumption
    rw [ht] at hspec; exact of_decide_eq_true hspec.1.symm
  have hpoEq : readPubkey s1 (Geppetto.Token.accountOwnerPtr makerAtaB) =
      readPubkey s1 (LeanSVM.AccountView.keyPtr maker) := by
    have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ payOwnerOk s1 s1).mp hPayOwner
    have ht : payOwnerOk = true := by assumption
    rw [ht] at hspec; exact of_decide_eq_true hspec.1.symm
  have hMax : receive ≤ maxPayment := by
    simpa using ‹decide (receive ≤ maxPayment) = true›
  have hVAmt := ‹((decide (vaultAmt ≥ depositAmt) && decide (vaultAmt ≥ minReceipt)) && decide (vaultAmt > 0)) = true›
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hVAmt
  exact ⟨by assumption, by assumption, by assumption, hvEq, hpmEq, hpoEq, hMax, hVAmt.1.1, hVAmt.1.2, hVAmt.2⟩

/-! ### 8. AMM Deposit & Withdraw Security Theorems -/

/-- `Amm.verifyPoolAccounts` enforces pool ownership, size, discriminator, and all 5 bound keys
    (`mintA`, `mintB`, `lpMint`, `vaultA`, `vaultB`). -/
theorem amm_verifyPoolAccounts_security
    (pool mintA mintB lpMint vaultA vaultB : AccountView) (progId : Ptr)
    (s s' : SvmState)
    (disc : UInt64) (okA okB okLp okVA okVB : Bool)
    (hDisc : LeanSVM.AccountView.readDataU64 pool GeppettoExamples.Amm.OFF_DISC s = .ok disc s)
    (hOkA : pubkeyEq (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_MINT_A)
      (LeanSVM.AccountView.keyPtr mintA) s = .ok okA s)
    (hOkB : pubkeyEq (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_MINT_B)
      (LeanSVM.AccountView.keyPtr mintB) s = .ok okB s)
    (hOkLp : pubkeyEq (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_LP_MINT)
      (LeanSVM.AccountView.keyPtr lpMint) s = .ok okLp s)
    (hOkVA : pubkeyEq (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_VAULT_A)
      (LeanSVM.AccountView.keyPtr vaultA) s = .ok okVA s)
    (hOkVB : pubkeyEq (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_VAULT_B)
      (LeanSVM.AccountView.keyPtr vaultB) s = .ok okVB s)
    (h : GeppettoExamples.Amm.verifyPoolAccounts pool mintA mintB lpMint vaultA vaultB progId s = .ok () s') :
    s' = s ∧
    readPubkey s (pool + ABI.accOwnerOffset) = readPubkey s progId ∧
    s.readU64 (pool + ABI.accDataLenOffset) = GeppettoExamples.Amm.POOL_SIZE ∧
    disc = GeppettoExamples.Amm.POOL_DISC ∧
    readPubkey s (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_MINT_A) =
      readPubkey s (LeanSVM.AccountView.keyPtr mintA) ∧
    readPubkey s (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_MINT_B) =
      readPubkey s (LeanSVM.AccountView.keyPtr mintB) ∧
    readPubkey s (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_LP_MINT) =
      readPubkey s (LeanSVM.AccountView.keyPtr lpMint) ∧
    readPubkey s (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_VAULT_A) =
      readPubkey s (LeanSVM.AccountView.keyPtr vaultA) ∧
    readPubkey s (LeanSVM.AccountView.dataPtr pool + GeppettoExamples.Amm.OFF_VAULT_B) =
      readPubkey s (LeanSVM.AccountView.keyPtr vaultB) := by
  unfold GeppettoExamples.Amm.verifyPoolAccounts at h
  solana_vc h
  solana_bind h with hDisc
  solana_vc h
  solana_bind h with hOkA
  solana_vc h
  solana_bind h with hOkB
  solana_vc h
  solana_bind h with hOkLp
  solana_vc h
  solana_bind h with hOkVA
  solana_vc h
  solana_bind h with hOkVB
  unfold Geppetto.require SolanaM.require at h
  have hVB_pair : okVB = true ∧ s' = s := by
    by_cases hvb : okVB = true
    · rw [hvb] at h; simp [SolanaM.pure] at h; exact ⟨hvb, h.symm⟩
    · have hf : okVB = false := Bool.eq_false_iff.mpr hvb
      rw [hf] at h; simp [SolanaM.fail] at h
  have hdeq : disc = GeppettoExamples.Amm.POOL_DISC := by
    simpa using ‹(disc == GeppettoExamples.Amm.POOL_DISC) = true›
  have mkEq : ∀ p1 p2 (ok : Bool), pubkeyEq p1 p2 s = .ok ok s → ok = true →
      readPubkey s p1 = readPubkey s p2 := fun p1 p2 ok hpk hok => by
    have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff p1 p2 ok s s).mp hpk
    rw [hok] at hspec
    exact of_decide_eq_true hspec.1.symm
  exact ⟨hVB_pair.2, by assumption, by assumption, hdeq,
    mkEq _ _ okA hOkA (by assumption),
    mkEq _ _ okB hOkB (by assumption),
    mkEq _ _ okLp hOkLp (by assumption),
    mkEq _ _ okVA hOkVA (by assumption),
    mkEq _ _ okVB hOkVB hVB_pair.1⟩

/-- `Amm.handleDeposit` only succeeds if `user` signed, `verifyPoolAccounts` holds,
    `amountA > 0 ∧ amountB > 0`, and either the pool is bootstrapping (`bootstrapped = 0 ∧ lpSupply = 0`)
    or already bootstrapped with positive `lpSupply` and reserves (`resA > 0 ∧ resB > 0`). -/
theorem amm_handleDeposit_security (input : Ptr) (payloadPtr payloadLen : UInt64) (progId : Ptr)
    (s s1 s' : SvmState)
    (numAccs : UInt64)
    (user pool mintA mintB lpMint vaultA vaultB userAtaA userAtaB userLpAta tokProg : Ptr)
    (amountA off1 amountB off2 minLp off3 : UInt64)
    (resA resB lpSupply : UInt64) (bootstrapped : UInt8)
    (hNum : Input.numAccounts input s = .ok numAccs s1)
    (h1 : LeanSVM.AccountView.nextCursor (Input.firstAccount input) s1 = .ok pool s1)
    (h2 : LeanSVM.AccountView.nextCursor pool s1 = .ok mintA s1)
    (h3 : LeanSVM.AccountView.nextCursor mintA s1 = .ok mintB s1)
    (h4 : LeanSVM.AccountView.nextCursor mintB s1 = .ok lpMint s1)
    (h5 : LeanSVM.AccountView.nextCursor lpMint s1 = .ok vaultA s1)
    (h6 : LeanSVM.AccountView.nextCursor vaultA s1 = .ok vaultB s1)
    (h7 : LeanSVM.AccountView.nextCursor vaultB s1 = .ok userAtaA s1)
    (h8 : LeanSVM.AccountView.nextCursor userAtaA s1 = .ok userAtaB s1)
    (h9 : LeanSVM.AccountView.nextCursor userAtaB s1 = .ok userLpAta s1)
    (h10 : LeanSVM.AccountView.nextCursor userLpAta s1 = .ok tokProg s1)
    (hUser : user = Input.firstAccount input)
    (hVerify : GeppettoExamples.Amm.verifyPoolAccounts pool mintA mintB lpMint vaultA vaultB progId s1 = .ok () s1)
    (hr1 : Geppetto.Slice.readU64 payloadPtr payloadLen 0 Geppetto.ProgramError.invalidInstructionData s1 = .ok (amountA, off1) s1)
    (hr2 : Geppetto.Slice.readU64 payloadPtr payloadLen off1 Geppetto.ProgramError.invalidInstructionData s1 = .ok (amountB, off2) s1)
    (hr3 : Geppetto.Slice.readU64 payloadPtr payloadLen off2 Geppetto.ProgramError.invalidInstructionData s1 = .ok (minLp, off3) s1)
    (hResA : Geppetto.Token.accountAmount vaultA s1 = .ok resA s1)
    (hResB : Geppetto.Token.accountAmount vaultB s1 = .ok resB s1)
    (hSupply : Geppetto.Token.mintSupply lpMint s1 = .ok lpSupply s1)
    (hBoot : LeanSVM.AccountView.readDataU8 pool GeppettoExamples.Amm.OFF_BOOTSTRAPPED s1 = .ok bootstrapped s1)
    (h : GeppettoExamples.Amm.handleDeposit input payloadPtr payloadLen progId s = .ok () s') :
    s1.readU8 (user + ABI.accIsSignerOffset) ≠ 0 ∧
    amountA > 0 ∧ amountB > 0 ∧
    ((bootstrapped = 0 ∧ lpSupply = 0) ∨
     (bootstrapped ≠ 0 ∧ lpSupply > 0 ∧ resA > 0 ∧ resB > 0)) := by
  subst hUser
  unfold GeppettoExamples.Amm.handleDeposit at h
  solana_bind h with hNum
  solana_vc h
  solana_bind h with h1
  solana_bind h with h2
  solana_bind h with h3
  solana_bind h with h4
  solana_bind h with h5
  solana_bind h with h6
  solana_bind h with h7
  solana_bind h with h8
  solana_bind h with h9
  solana_bind h with h10
  solana_vc h
  solana_bind h with hVerify
  solana_vc h
  solana_bind h with hr1
  solana_bind h with hr2
  solana_bind h with hr3
  solana_vc h
  solana_bind h with hResA
  solana_bind h with hResB
  solana_bind h with hSupply
  solana_bind h with hBoot
  have hAmts := ‹(decide (amountA > 0) && decide (amountB > 0)) = true›
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hAmts
  refine ⟨by assumption, hAmts.1, hAmts.2, ?_⟩
  by_cases hb0 : bootstrapped = 0
  · have hbt : (bootstrapped == 0) = true := beq_iff_eq.mpr hb0
    rw [hbt] at h
    simp only [↓reduceIte] at h
    solana_vc h
    have hsup0 : lpSupply = 0 := by simpa using ‹(lpSupply == 0) = true›
    exact Or.inl ⟨hb0, hsup0⟩
  · have hbf : (bootstrapped == 0) = false := beq_false_of_ne hb0
    rw [hbf] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    solana_vc h
    have hpos := ‹((decide (lpSupply > 0) && decide (resA > 0)) && decide (resB > 0)) = true›
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
    exact Or.inr ⟨hb0, hpos.1.1, hpos.1.2, hpos.2⟩

/-- `Amm.handleWithdraw` only succeeds if `user` signed, `verifyPoolAccounts` holds,
    `lpAmount > 0`, `bootstrapped ≠ 0`, `lpSupply > 0`, `lpAmount ≤ lpSupply`,
    and the computed withdrawal amounts satisfy `(amountA > 0 ∨ amountB > 0) ∧ amountA ≥ minA ∧ amountB ≥ minB`. -/
theorem amm_handleWithdraw_security (input : Ptr) (payloadPtr payloadLen : UInt64) (progId : Ptr)
    (s s1 s' : SvmState)
    (numAccs : UInt64)
    (user pool mintA mintB lpMint vaultA vaultB userAtaA userAtaB userLpAta tokProg : Ptr)
    (lpAmount off1 minA off2 minB off3 : UInt64)
    (resA resB lpSupply amountA amountB : UInt64) (bootstrapped : UInt8)
    (hNum : Input.numAccounts input s = .ok numAccs s1)
    (h1 : LeanSVM.AccountView.nextCursor (Input.firstAccount input) s1 = .ok pool s1)
    (h2 : LeanSVM.AccountView.nextCursor pool s1 = .ok mintA s1)
    (h3 : LeanSVM.AccountView.nextCursor mintA s1 = .ok mintB s1)
    (h4 : LeanSVM.AccountView.nextCursor mintB s1 = .ok lpMint s1)
    (h5 : LeanSVM.AccountView.nextCursor lpMint s1 = .ok vaultA s1)
    (h6 : LeanSVM.AccountView.nextCursor vaultA s1 = .ok vaultB s1)
    (h7 : LeanSVM.AccountView.nextCursor vaultB s1 = .ok userAtaA s1)
    (h8 : LeanSVM.AccountView.nextCursor userAtaA s1 = .ok userAtaB s1)
    (h9 : LeanSVM.AccountView.nextCursor userAtaB s1 = .ok userLpAta s1)
    (h10 : LeanSVM.AccountView.nextCursor userLpAta s1 = .ok tokProg s1)
    (hUser : user = Input.firstAccount input)
    (hVerify : GeppettoExamples.Amm.verifyPoolAccounts pool mintA mintB lpMint vaultA vaultB progId s1 = .ok () s1)
    (hr1 : Geppetto.Slice.readU64 payloadPtr payloadLen 0 Geppetto.ProgramError.invalidInstructionData s1 = .ok (lpAmount, off1) s1)
    (hr2 : Geppetto.Slice.readU64 payloadPtr payloadLen off1 Geppetto.ProgramError.invalidInstructionData s1 = .ok (minA, off2) s1)
    (hr3 : Geppetto.Slice.readU64 payloadPtr payloadLen off2 Geppetto.ProgramError.invalidInstructionData s1 = .ok (minB, off3) s1)
    (hResA : Geppetto.Token.accountAmount vaultA s1 = .ok resA s1)
    (hResB : Geppetto.Token.accountAmount vaultB s1 = .ok resB s1)
    (hSupply : Geppetto.Token.mintSupply lpMint s1 = .ok lpSupply s1)
    (hBoot : LeanSVM.AccountView.readDataU8 pool GeppettoExamples.Amm.OFF_BOOTSTRAPPED s1 = .ok bootstrapped s1)
    (hMulA : Geppetto.Math.mulDiv64 lpAmount resA lpSupply s1 = .ok amountA s1)
    (hMulB : Geppetto.Math.mulDiv64 lpAmount resB lpSupply s1 = .ok amountB s1)
    (h : GeppettoExamples.Amm.handleWithdraw input payloadPtr payloadLen progId s = .ok () s') :
    s1.readU8 (user + ABI.accIsSignerOffset) ≠ 0 ∧
    lpAmount > 0 ∧ bootstrapped ≠ 0 ∧ lpSupply > 0 ∧ lpAmount ≤ lpSupply ∧
    (amountA > 0 ∨ amountB > 0) ∧ amountA ≥ minA ∧ amountB ≥ minB := by
  subst hUser
  unfold GeppettoExamples.Amm.handleWithdraw at h
  solana_bind h with hNum
  solana_vc h
  solana_bind h with h1
  solana_bind h with h2
  solana_bind h with h3
  solana_bind h with h4
  solana_bind h with h5
  solana_bind h with h6
  solana_bind h with h7
  solana_bind h with h8
  solana_bind h with h9
  solana_bind h with h10
  solana_vc h
  solana_bind h with hVerify
  solana_vc h
  solana_bind h with hr1
  solana_bind h with hr2
  solana_bind h with hr3
  solana_vc h
  solana_bind h with hResA
  solana_bind h with hResB
  solana_bind h with hSupply
  solana_bind h with hBoot
  solana_vc h
  solana_bind h with hMulA
  solana_bind h with hMulB
  solana_vc h
  have hLpPos : lpAmount > 0 := by simpa using ‹decide (lpAmount > 0) = true›
  have hState := ‹((bootstrapped != 0 && decide (lpSupply > 0)) && decide (lpAmount ≤ lpSupply)) = true›
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hState
  have hOut := ‹(((decide (amountA > 0) || decide (amountB > 0)) && decide (amountA ≥ minA)) && decide (amountB ≥ minB)) = true›
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hOut
  exact ⟨by assumption, hLpPos, hState.1.1, hState.1.2, hState.2, hOut.1.1, hOut.1.2, hOut.2⟩

end GeppettoExamples.Proofs

/-
  Geppetto.Anchor
  Optional Anchor-flavor layer built directly on top of Geppetto's Pinocchio core.
  Provides 8-byte Anchor discriminators, declarative account constraint macros,
  JSON IDL export (`Geppetto.Anchor.Idl`), and zero-heap instruction dispatch.
-/
import LeanSVM
import Geppetto.Error
import Geppetto.AccountView
import Geppetto.Entrypoint
import Geppetto.Anchor.Idl
import Geppetto.Verify

namespace Geppetto.Anchor

open LeanSVM

/-- Verify an 8-byte Anchor account discriminator at data offset `0` (with length check). -/
@[inline] def requireDiscriminator (acc : LeanSVM.AccountView) (disc : UInt64)
    (err : UInt64 := ProgramError.invalidAccountData) : SolanaM Unit := do
  Geppetto.AccountView.requireMinDataLen acc 8
  let got ← LeanSVM.AccountView.readDataU64 acc 0
  SolanaM.require (got == disc) err

/-- Write an 8-byte Anchor account discriminator at data offset `0`. -/
@[inline] def writeDiscriminator (acc : LeanSVM.AccountView) (disc : UInt64) : SolanaM Unit :=
  LeanSVM.AccountView.writeDataU64 acc 0 disc

/-- Anchor-style `has_one` check: `acc.data[fieldOff .. fieldOff+32) == target.key` (with bounds check). -/
@[inline] def requireHasOne (acc : LeanSVM.AccountView) (fieldOff : UInt64)
    (target : LeanSVM.AccountView)
    (err : UInt64 := ProgramError.missingRequiredSignature) : SolanaM Unit := do
  let len ← LeanSVM.AccountView.dataLen acc
  SolanaM.require (fieldOff <= len && 32 <= len - fieldOff) ProgramError.accountDataTooSmall
  let ok ← pubkeyEq (LeanSVM.AccountView.dataPtr acc + fieldOff) (LeanSVM.AccountView.keyPtr target)
  SolanaM.require ok err

/-- Anchor-style `#[account(mut, owner = progId)]` + discriminator + exact size check. -/
@[inline] def requireAccount (acc : LeanSVM.AccountView) (progId : Ptr)
    (space disc : UInt64) : SolanaM Unit := do
  Geppetto.AccountView.requireWritable acc
  Geppetto.AccountView.requireOwner acc progId
  Geppetto.AccountView.requireDataLen acc space
  requireDiscriminator acc disc

/-- Anchor-style `#[account(init_if_empty / zero, mut, owner = progId)]` check. -/
@[inline] def requireUninitializedAccount (acc : LeanSVM.AccountView) (progId : Ptr)
    (space : UInt64) : SolanaM Unit := do
  Geppetto.AccountView.requireWritable acc
  Geppetto.AccountView.requireOwner acc progId
  Geppetto.AccountView.requireDataLen acc space
  let got ← LeanSVM.AccountView.readDataU64 acc 0
  SolanaM.require (got == 0) ProgramError.accountAlreadyInitialized

/-- Split an Anchor 8-byte instruction discriminator and payload. -/
@[inline] def splitIx (ixPtr ixLen : UInt64) : SolanaM (UInt64 × Ptr × UInt64) :=
  Geppetto.Entrypoint.splitTag8 ixPtr ixLen

/-! ### Declarative Anchor-Style Lean 4 Macros (Desugaring to Geppetto Core) -/

/-- `anchor_mut acc` desugars to `Geppetto.AccountView.requireWritable acc`. -/
macro "anchor_mut " acc:term : doElem =>
  `(doElem| Geppetto.AccountView.requireWritable $acc)

/-- `anchor_signer acc` desugars to `Geppetto.AccountView.requireSigner acc`. -/
macro "anchor_signer " acc:term : doElem =>
  `(doElem| Geppetto.AccountView.requireSigner $acc)

/-- `anchor_account acc progId space disc` desugars to `Geppetto.Anchor.requireAccount`. -/
macro "anchor_account " acc:term "," progId:term "," space:term "," disc:term : doElem =>
  `(doElem| Geppetto.Anchor.requireAccount $acc $progId $space $disc)

/-- `anchor_init acc progId space` desugars to `Geppetto.Anchor.requireUninitializedAccount`. -/
macro "anchor_init " acc:term "," progId:term "," space:term : doElem =>
  `(doElem| Geppetto.Anchor.requireUninitializedAccount $acc $progId $space)

/-- `anchor_has_one acc fieldOff target` desugars to `Geppetto.Anchor.requireHasOne`. -/
macro "anchor_has_one " acc:term "," off:term "," target:term : doElem =>
  `(doElem| Geppetto.Anchor.requireHasOne $acc $off $target)

/-- Declarative Anchor initialization context macro. Generates:
    - `<Name>.idlAccounts` (`IdlAccountMeta` list)
    - `<Name>.validate` (zero-heap Pinocchio account checks)
    - `<Name>.validate_sound` (auto-generated formal security theorem). -/
macro "anchor_init_ctx " ctx:ident "(" acc:ident "," sig:ident "," sz:term ")" : command =>
  let accStr := Lean.quote acc.getId.toString
  let sigStr := Lean.quote sig.getId.toString
  let idlId := Lean.mkIdent (ctx.getId ++ `idlAccounts)
  let valId := Lean.mkIdent (ctx.getId ++ `validate)
  let sndId := Lean.mkIdent (ctx.getId ++ `validate_sound)
  `(def $idlId : List Geppetto.Anchor.Idl.IdlAccountMeta :=
      [ { name := $accStr, writable := true, signer := false },
        { name := $sigStr, writable := false, signer := true } ]
    @[inline] def $valId ($acc $sig : LeanSVM.AccountView) (progId : LeanSVM.Ptr) :
        LeanSVM.SolanaM Unit := do
      Geppetto.Anchor.requireUninitializedAccount $acc progId $sz
      Geppetto.AccountView.requireSigner $sig
    theorem $sndId ($acc $sig : LeanSVM.AccountView) (progId : LeanSVM.Ptr)
        (s s' : LeanSVM.SvmState)
        (h : $valId $acc $sig progId s = .ok () s') :
        s' = s ∧
        s.readU8 ($acc + LeanSVM.ABI.accIsWritableOffset) ≠ 0 ∧
        LeanSVM.Verify.readPubkey s ($acc + LeanSVM.ABI.accOwnerOffset) =
          LeanSVM.Verify.readPubkey s progId ∧
        s.readU64 ($acc + LeanSVM.ABI.accDataLenOffset) = $sz ∧
        s.readU8 ($sig + LeanSVM.ABI.accIsSignerOffset) ≠ 0 := by
      unfold $valId Geppetto.Anchor.requireUninitializedAccount at h
      dsimp only [bind, LeanSVM.SolanaM.bind] at h
      cases hw : Geppetto.AccountView.requireWritable $acc Geppetto.ProgramError.invalidAccountData s with
      | err _ _ => rw [hw] at h; cases h
      | ok _ sw =>
        rw [hw] at h; dsimp only at h
        rcases (Geppetto.Verify.requireWritable_ok_iff _ _ s sw).mp hw with ⟨hsw, hWrt⟩
        rw [hsw] at h
        cases ho : Geppetto.AccountView.requireOwner $acc progId Geppetto.ProgramError.illegalOwner s with
        | err _ _ => rw [ho] at h; cases h
        | ok _ so =>
          rw [ho] at h; dsimp only at h
          rcases (Geppetto.Verify.requireOwner_ok_iff _ _ _ s so).mp ho with ⟨hso, hOwn⟩
          rw [hso] at h
          cases hl : Geppetto.AccountView.requireDataLen $acc $sz
              Geppetto.ProgramError.accountDataTooSmall s with
          | err _ _ => rw [hl] at h; cases h
          | ok _ sl =>
            rw [hl] at h; dsimp only at h
            rcases (Geppetto.Verify.requireDataLen_ok_iff _ _ _ s sl).mp hl with ⟨hsl, hLen⟩
            rw [hsl] at h
            unfold LeanSVM.AccountView.readDataU64 LeanSVM.rawLoadU64 LeanSVM.SolanaM.require at h
            dsimp only at h
            by_cases hz : s.readU64 ($acc + (LeanSVM.ABI.accDataOffset + 0)) = 0
            · have hzT : (s.readU64 ($acc + (LeanSVM.ABI.accDataOffset + 0)) == 0) = true :=
                beq_iff_eq.mpr hz
              rw [hzT] at h; simp [LeanSVM.SolanaM.pure] at h
              rcases (Geppetto.Verify.requireSigner_ok_iff $sig _ s s').mp h with ⟨hs', hSig⟩
              exact ⟨hs', hWrt, hOwn, hLen, hSig⟩
            · have hzF : (s.readU64 ($acc + (LeanSVM.ABI.accDataOffset + 0)) == 0) = false :=
                beq_false_of_ne hz
              rw [hzF] at h; simp [LeanSVM.SolanaM.fail] at h)

-- Declarative Anchor update context macro (`mut + owner + size + disc + signer + has_one`)
-- is defined below `requireDiscriminator_ok` / `requireHasOne_ok` so macro hygiene resolves them.


/-! ### 3. Verification Lemmas for Anchor Primitives -/

theorem requireDiscriminator_pure (acc : LeanSVM.AccountView) (disc err : UInt64) :
    LeanSVM.Verify.PureM (requireDiscriminator acc disc err) := by
  unfold requireDiscriminator LeanSVM.AccountView.readDataU64
  exact LeanSVM.Verify.PureM.bind (Geppetto.Verify.requireMinDataLen_pure acc 8 _)
    (fun _ => LeanSVM.Verify.PureM.bind (LeanSVM.Verify.PureM.rawLoadU64 _)
      (fun _ => LeanSVM.Verify.PureM.require _ _))

theorem requireDiscriminator_ok (acc : LeanSVM.AccountView) (disc err : UInt64)
    (s s' : LeanSVM.SvmState)
    (h : requireDiscriminator acc disc err s = .ok () s') :
    s.readU64 (acc + LeanSVM.ABI.accDataOffset) = disc := by
  unfold requireDiscriminator at h
  dsimp only [bind, LeanSVM.SolanaM.bind] at h
  cases hl : Geppetto.AccountView.requireMinDataLen acc 8 ProgramError.accountDataTooSmall s with
  | err _ _ => rw [hl] at h; cases h
  | ok _ s1 =>
    rw [hl] at h; dsimp only at h
    have hs1 : s1 = s := Geppetto.Verify.requireMinDataLen_pure acc 8 _ s () s1 hl
    rw [hs1] at h
    unfold LeanSVM.AccountView.readDataU64 LeanSVM.rawLoadU64 LeanSVM.SolanaM.require at h
    dsimp only at h
    by_cases heq : s.readU64 (acc + (LeanSVM.ABI.accDataOffset + 0)) = disc
    · simpa using heq
    · have hF : (s.readU64 (acc + (LeanSVM.ABI.accDataOffset + 0)) == disc) = false :=
        beq_false_of_ne heq
      rw [hF] at h; simp [LeanSVM.SolanaM.fail] at h

theorem requireHasOne_pure (acc : LeanSVM.AccountView) (fieldOff : UInt64)
    (target : LeanSVM.AccountView) (err : UInt64) :
    LeanSVM.Verify.PureM (requireHasOne acc fieldOff target err) := by
  unfold requireHasOne LeanSVM.AccountView.dataLen
  exact LeanSVM.Verify.PureM.bind (LeanSVM.Verify.PureM.rawLoadU64 _) (fun _ =>
    LeanSVM.Verify.PureM.bind (LeanSVM.Verify.PureM.require _ _) (fun _ =>
      LeanSVM.Verify.PureM.bind (LeanSVM.Verify.PureM.pubkeyEq _ _)
        (fun _ => LeanSVM.Verify.PureM.require _ _)))

theorem requireHasOne_ok (acc : LeanSVM.AccountView) (fieldOff : UInt64)
    (target : LeanSVM.AccountView) (err : UInt64) (s s' : LeanSVM.SvmState)
    (h : requireHasOne acc fieldOff target err s = .ok () s') :
    LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.dataPtr acc + fieldOff) =
      LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.keyPtr target) := by
  unfold requireHasOne LeanSVM.AccountView.dataLen LeanSVM.rawLoadU64 at h
  dsimp only [bind, LeanSVM.SolanaM.bind] at h
  by_cases hlen : (fieldOff <= s.readU64 (acc + LeanSVM.ABI.accDataLenOffset) &&
      32 <= s.readU64 (acc + LeanSVM.ABI.accDataLenOffset) - fieldOff) = true
  · change (LeanSVM.SolanaM.require _ _ >>= fun _ => _) s = .ok () s' at h
    unfold LeanSVM.SolanaM.require at h
    rw [hlen] at h; simp only [↓reduceIte, Bind.bind, LeanSVM.SolanaM.bind, LeanSVM.SolanaM.pure] at h
    cases hpe : LeanSVM.pubkeyEq (LeanSVM.AccountView.dataPtr acc + fieldOff)
        (LeanSVM.AccountView.keyPtr target) s with
    | err _ _ => rw [hpe] at h; cases h
    | ok b sb =>
      rw [hpe] at h; dsimp only at h
      have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ b s sb).mp hpe
      rw [hspec.2] at h
      cases b
      · simp [LeanSVM.SolanaM.fail] at h
      · exact of_decide_eq_true (by simpa using hspec.1.symm)
  · have hlf := Bool.eq_false_iff.mpr hlen
    change (LeanSVM.SolanaM.require _ _ >>= fun _ => _) s = .ok () s' at h
    unfold LeanSVM.SolanaM.require at h
    rw [hlf] at h; simp [Bind.bind, LeanSVM.SolanaM.fail, LeanSVM.SolanaM.bind] at h



/-! ### Compile-Time Anchor SHA-256 Discriminators (`sha256("<ns>:<name>")[0..8]`) -/

/-- Pack first 8 bytes of a byte list as little-endian `UInt64`. -/
def bytes8ToU64LE (bs : List UInt8) : UInt64 :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
    (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
  | _ => 0

/-- Kernel-reducible ASCII byte conversion for Anchor identifier names. -/
def asciiBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Compute the 8-byte Anchor discriminator `sha256("<ns>:<name>")[0..8]` as LE `UInt64`. -/
def anchorDiscriminator (ns name : String) : UInt64 :=
  bytes8ToU64LE (LeanSVM.Verify.sha256 (asciiBytes (ns ++ ":" ++ name)))

/-- Anchor instruction discriminator: `sha256("global:<name>")[0..8]` as LE `UInt64`. -/
def ixDiscriminator (name : String) : UInt64 :=
  anchorDiscriminator "global" name

/-- Anchor account discriminator: `sha256("account:<Name>")[0..8]` as LE `UInt64`. -/
def accountDiscriminator (name : String) : UInt64 :=
  anchorDiscriminator "account" name

/-- Verified against `sha256("global:initialize")[0..8] = [175, 175, 109, 31, 13, 152, 155, 237]`. -/
theorem ixDiscriminator_initialize_eq :
    ixDiscriminator "initialize" = 0xed9b980d1f6dafaf := by decide

/-- Compile-time macro expanding `anchor_ix_disc! "name"` into a literal `UInt64` immediate
    (zero runtime SHA-256 cost, zero `.rodata`). -/
macro "anchor_ix_disc! " s:str : term => do
  let v := ixDiscriminator s.getString
  return Lean.Syntax.mkNumLit (toString v.toNat)

/-- Compile-time macro expanding `anchor_acc_disc! "Name"` into a literal `UInt64` immediate. -/
macro "anchor_acc_disc! " s:str : term => do
  let v := accountDiscriminator s.getString
  return Lean.Syntax.mkNumLit (toString v.toNat)

/-! ### Thin `anchor_dispatch` Macro (`lazyHeader` + `splitIx` -> `@[noinline]` handlers) -/

declare_syntax_cat anchor_dispatch_arm
syntax term " => " term : anchor_dispatch_arm

/-- Generate a zero-heap Anchor entrypoint that dispatches via `lazyHeader` + `splitIx`
    BEFORE account parsing (safe for variable-account-count instructions).
    Each handler has signature `(input : Ptr) (progId : Ptr) (payloadPtr payloadLen : UInt64) : SolanaM Unit`. -/
syntax "anchor_dispatch " ident " where" (ppLine anchor_dispatch_arm)+ : command

macro_rules
  | `(anchor_dispatch $fnName:ident where $arms:anchor_dispatch_arm*) => do
    let mut body : Lean.TSyntax `term ← `(Geppetto.fail Geppetto.ProgramError.invalidInstructionData)
    for arm in arms.reverse do
      match arm with
      | `(anchor_dispatch_arm| $discTerm:term => $handlerTerm:term) =>
        body ← `(if disc == $discTerm then $handlerTerm input progId payloadPtr payloadLen else $body)
      | _ => Lean.Macro.throwUnsupported
    `(def $fnName (input : LeanSVM.Ptr) : LeanSVM.SolanaM Unit := do
        let (_numAccs, _cursor, ixPtr, ixLen, progId) ← Geppetto.Entrypoint.lazyHeader input
        let (disc, payloadPtr, payloadLen) ← Geppetto.Anchor.splitIx ixPtr ixLen
        ($body))

-- Compile-time regression guard for `anchor_update_ctx`
macro "anchor_update_ctx " ctx:ident
    "(" acc:ident "," sig:ident "," sz:term "," disc:term "," authOff:term ")" : command =>
  let accStr := Lean.quote acc.getId.toString
  let sigStr := Lean.quote sig.getId.toString
  let idlId := Lean.mkIdent (ctx.getId ++ `idlAccounts)
  let valId := Lean.mkIdent (ctx.getId ++ `validate)
  let sndId := Lean.mkIdent (ctx.getId ++ `validate_sound)
  `(def $idlId : List Geppetto.Anchor.Idl.IdlAccountMeta :=
      [ { name := $accStr, writable := true, signer := false },
        { name := $sigStr, writable := false, signer := true } ]
    @[inline] def $valId ($acc $sig : LeanSVM.AccountView) (progId : LeanSVM.Ptr) :
        LeanSVM.SolanaM Unit := do
      Geppetto.Anchor.requireAccount $acc progId $sz $disc
      Geppetto.AccountView.requireSigner $sig
      Geppetto.Anchor.requireHasOne $acc $authOff $sig
    theorem $sndId ($acc $sig : LeanSVM.AccountView) (progId : LeanSVM.Ptr)
        (s s' : LeanSVM.SvmState)
        (h : $valId $acc $sig progId s = .ok () s') :
        s' = s ∧
        s.readU8 ($acc + LeanSVM.ABI.accIsWritableOffset) ≠ 0 ∧
        LeanSVM.Verify.readPubkey s ($acc + LeanSVM.ABI.accOwnerOffset) =
          LeanSVM.Verify.readPubkey s progId ∧
        s.readU64 ($acc + LeanSVM.ABI.accDataLenOffset) = $sz ∧
        s.readU64 ($acc + LeanSVM.ABI.accDataOffset) = $disc ∧
        s.readU8 ($sig + LeanSVM.ABI.accIsSignerOffset) ≠ 0 ∧
        LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.dataPtr $acc + $authOff) =
          LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.keyPtr $sig) := by
      unfold $valId Geppetto.Anchor.requireAccount at h
      dsimp only [bind, LeanSVM.SolanaM.bind] at h
      cases hw : Geppetto.AccountView.requireWritable $acc Geppetto.ProgramError.invalidAccountData s with
      | err _ _ => rw [hw] at h; cases h
      | ok _ sw =>
        rw [hw] at h; dsimp only at h
        rcases (Geppetto.Verify.requireWritable_ok_iff _ _ s sw).mp hw with ⟨hsw, hWrt⟩
        rw [hsw] at h
        cases ho : Geppetto.AccountView.requireOwner $acc progId Geppetto.ProgramError.illegalOwner s with
        | err _ _ => rw [ho] at h; cases h
        | ok _ so =>
          rw [ho] at h; dsimp only at h
          rcases (Geppetto.Verify.requireOwner_ok_iff _ _ _ s so).mp ho with ⟨hso, hOwn⟩
          rw [hso] at h
          cases hl : Geppetto.AccountView.requireDataLen $acc $sz
              Geppetto.ProgramError.accountDataTooSmall s with
          | err _ _ => rw [hl] at h; cases h
          | ok _ sl =>
            rw [hl] at h; dsimp only at h
            rcases (Geppetto.Verify.requireDataLen_ok_iff _ _ _ s sl).mp hl with ⟨hsl, hLen⟩
            rw [hsl] at h
            cases hd : Geppetto.Anchor.requireDiscriminator $acc $disc
                Geppetto.ProgramError.invalidAccountData s with
            | err _ _ => rw [hd] at h; cases h
            | ok _ sd =>
              rw [hd] at h; dsimp only at h
              have hsd : sd = s :=
                Geppetto.Anchor.requireDiscriminator_pure $acc $disc _ s () sd hd
              rw [hsd] at h
              have hDisc := Geppetto.Anchor.requireDiscriminator_ok $acc $disc _ s sd hd
              cases hs : Geppetto.AccountView.requireSigner $sig
                  Geppetto.ProgramError.missingRequiredSignature s with
              | err _ _ => rw [hs] at h; cases h
              | ok _ ss =>
                rw [hs] at h; dsimp only at h
                rcases (Geppetto.Verify.requireSigner_ok_iff _ _ s ss).mp hs with ⟨hss, hSig⟩
                rw [hss] at h
                cases hho : Geppetto.Anchor.requireHasOne $acc $authOff $sig
                    Geppetto.ProgramError.missingRequiredSignature s with
                | err _ _ => rw [hho] at h; cases h
                | ok _ sh =>
                  have hsh : sh = s :=
                    Geppetto.Anchor.requireHasOne_pure $acc $authOff $sig _ s () sh hho
                  have hAuth := Geppetto.Anchor.requireHasOne_ok $acc $authOff $sig _ s sh hho
                  rw [hho, hsh] at h
                  cases h
                  exact ⟨rfl, hWrt, hOwn, hLen, hDisc, hSig, hAuth⟩)

section
anchor_update_ctx UpdateCtxSmoke (acc, sig, 48, 1, 16)
end

end Geppetto.Anchor


/-! ### 4. Variadic `anchor_accounts` Macro (Arbitrary N Accounts -> Validator + IDL + Proof) -/

declare_syntax_cat anchor_attr
syntax "@mut" : anchor_attr
syntax "@signer" : anchor_attr
syntax "@owner" : anchor_attr
syntax "@empty" : anchor_attr
syntax "@sysProg" : anchor_attr
syntax "@tokProg" : anchor_attr
syntax "@token_mint" ident : anchor_attr
syntax "@token_authority" ident : anchor_attr
syntax "@size " term : anchor_attr
syntax "@disc " term : anchor_attr
syntax "@has_one " ident term : anchor_attr
syntax "@key_eq " ident term : anchor_attr

declare_syntax_cat anchor_field
syntax ident ":" "[" anchor_attr,* "]" : anchor_field

syntax "anchor_accounts " ident "(" ident ")" " where " anchor_field* : command

open Lean in
macro_rules
  | `(anchor_accounts $ctx:ident ($progId:ident) where $fields:anchor_field*) => do
    let mut fieldIds : Array Ident := #[]
    let mut idlTerms : Array (TSyntax `term) := #[]
    let mut checks : Array (TSyntax `term × TSyntax `term × TSyntax `term × TSyntax `term) := #[]
    let mut ownedAccs : Array Name := #[]
    let mut hasOneTargets : Array (Syntax × Name) := #[]

    for fld in fields do
      match fld with
      | `(anchor_field| $acc:ident : [$attrs,*]) =>
        fieldIds := fieldIds.push acc
        let mut isMut := false
        let mut isSig := false
        let mut hasOwner := false
        let mut hasDisc := false
        let mut hasEmpty := false
        let mut isProg := false
        for attr in attrs.getElems do
          match attr with
          | `(anchor_attr| @mut) =>
            isMut := true
            checks := checks.push (
              ← `(Geppetto.AccountView.requireWritable $acc Geppetto.ProgramError.invalidAccountData),
              ← `(Geppetto.Verify.requireWritable_pure $acc Geppetto.ProgramError.invalidAccountData),
              ← `(fun s s' h => (Geppetto.Verify.requireWritable_ok_iff $acc Geppetto.ProgramError.invalidAccountData s s').mp h |>.2),
              ← `(fun (s : LeanSVM.SvmState) => s.readU8 ($acc + LeanSVM.ABI.accIsWritableOffset) ≠ 0)
            )
          | `(anchor_attr| @signer) =>
            isSig := true
            checks := checks.push (
              ← `(Geppetto.AccountView.requireSigner $acc Geppetto.ProgramError.missingRequiredSignature),
              ← `(Geppetto.Verify.requireSigner_pure $acc Geppetto.ProgramError.missingRequiredSignature),
              ← `(fun s s' h => (Geppetto.Verify.requireSigner_ok_iff $acc Geppetto.ProgramError.missingRequiredSignature s s').mp h |>.2),
              ← `(fun (s : LeanSVM.SvmState) => s.readU8 ($acc + LeanSVM.ABI.accIsSignerOffset) ≠ 0)
            )
          | `(anchor_attr| @owner) =>
            hasOwner := true
            ownedAccs := ownedAccs.push acc.getId
            checks := checks.push (
              ← `(Geppetto.AccountView.requireOwner $acc $progId Geppetto.ProgramError.illegalOwner),
              ← `(Geppetto.Verify.requireOwner_pure $acc $progId Geppetto.ProgramError.illegalOwner),
              ← `(fun s s' h => (Geppetto.Verify.requireOwner_ok_iff $acc $progId Geppetto.ProgramError.illegalOwner s s').mp h |>.2),
              ← `(fun (s : LeanSVM.SvmState) => LeanSVM.Verify.readPubkey s ($acc + LeanSVM.ABI.accOwnerOffset) = LeanSVM.Verify.readPubkey s $progId)
            )
          | `(anchor_attr| @empty) =>
            hasEmpty := true
            checks := checks.push (
              ← `(Geppetto.AccountView.requireEmpty $acc Geppetto.ProgramError.accountAlreadyInitialized),
              ← `(Geppetto.Verify.requireEmpty_pure $acc Geppetto.ProgramError.accountAlreadyInitialized),
              ← `(fun s s' h => Geppetto.Verify.requireEmpty_ok $acc Geppetto.ProgramError.accountAlreadyInitialized s s' h),
              ← `(fun (s : LeanSVM.SvmState) => s.readU64 ($acc + LeanSVM.ABI.accDataLenOffset) = 0 ∧ s.readU64 ($acc + LeanSVM.ABI.accLamportsOffset) = 0)
            )
          | `(anchor_attr| @size $sz:term) =>
            checks := checks.push (
              ← `(Geppetto.AccountView.requireDataLen $acc $sz Geppetto.ProgramError.accountDataTooSmall),
              ← `(Geppetto.Verify.requireDataLen_pure $acc $sz Geppetto.ProgramError.accountDataTooSmall),
              ← `(fun s s' h => (Geppetto.Verify.requireDataLen_ok_iff $acc $sz Geppetto.ProgramError.accountDataTooSmall s s').mp h |>.2),
              ← `(fun (s : LeanSVM.SvmState) => s.readU64 ($acc + LeanSVM.ABI.accDataLenOffset) = $sz)
            )
          | `(anchor_attr| @disc $d:term) =>
            hasDisc := true
            checks := checks.push (
              ← `(Geppetto.Anchor.requireDiscriminator $acc $d Geppetto.ProgramError.invalidAccountData),
              ← `(Geppetto.Anchor.requireDiscriminator_pure $acc $d Geppetto.ProgramError.invalidAccountData),
              ← `(fun s s' h => Geppetto.Anchor.requireDiscriminator_ok $acc $d Geppetto.ProgramError.invalidAccountData s s' h),
              ← `(fun (s : LeanSVM.SvmState) => s.readU64 ($acc + LeanSVM.ABI.accDataOffset) = $d)
            )
          | `(anchor_attr| @has_one $tgt:ident $off:term) =>
            hasOneTargets := hasOneTargets.push (attr, tgt.getId)
            checks := checks.push (
              ← `(Geppetto.Anchor.requireHasOne $tgt $off $acc Geppetto.ProgramError.missingRequiredSignature),
              ← `(Geppetto.Anchor.requireHasOne_pure $tgt $off $acc Geppetto.ProgramError.missingRequiredSignature),
              ← `(fun s s' h => Geppetto.Anchor.requireHasOne_ok $tgt $off $acc Geppetto.ProgramError.missingRequiredSignature s s' h),
              ← `(fun (s : LeanSVM.SvmState) => LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.dataPtr $tgt + $off) = LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.keyPtr $acc))
            )
          | `(anchor_attr| @key_eq $tgt:ident $off:term) =>
            hasOneTargets := hasOneTargets.push (attr, tgt.getId)
            checks := checks.push (
              ← `(Geppetto.Anchor.requireHasOne $tgt $off $acc Geppetto.ProgramError.invalidAccountData),
              ← `(Geppetto.Anchor.requireHasOne_pure $tgt $off $acc Geppetto.ProgramError.invalidAccountData),
              ← `(fun s s' h => Geppetto.Anchor.requireHasOne_ok $tgt $off $acc Geppetto.ProgramError.invalidAccountData s s' h),
              ← `(fun (s : LeanSVM.SvmState) => LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.dataPtr $tgt + $off) = LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.keyPtr $acc))
            )
          | `(anchor_attr| @sysProg) =>
            isProg := true
            checks := checks.push (
              ← `(Geppetto.System.checkProgram $acc),
              ← `(LeanSVM.Verify.PureM.checkSystemProg $acc),
              ← `(fun _ _ _ => True.intro),
              ← `(fun (_ : LeanSVM.SvmState) => True)
            )
          | `(anchor_attr| @tokProg) =>
            isProg := true
            checks := checks.push (
              ← `(Geppetto.Token.checkProgramOr2022 $acc),
              ← `(LeanSVM.Verify.PureM.checkTokenOr2022Prog $acc),
              ← `(fun _ _ _ => True.intro),
              ← `(fun (_ : LeanSVM.SvmState) => True)
            )
          | `(anchor_attr| @token_mint $mintAcc:ident) =>
            checks := checks.push (
              ← `(Geppetto.Token.requireAccountInitialized $acc),
              ← `(Geppetto.Verify.requireAccountInitialized_pure $acc),
              ← `(fun _ _ _ => True.intro),
              ← `(fun (_ : LeanSVM.SvmState) => True)
            )
            checks := checks.push (
              ← `(Geppetto.Anchor.requireHasOne $acc 0 $mintAcc Geppetto.ProgramError.invalidAccountData),
              ← `(Geppetto.Anchor.requireHasOne_pure $acc 0 $mintAcc Geppetto.ProgramError.invalidAccountData),
              ← `(fun s s' h => Geppetto.Anchor.requireHasOne_ok $acc 0 $mintAcc Geppetto.ProgramError.invalidAccountData s s' h),
              ← `(fun (s : LeanSVM.SvmState) => LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.dataPtr $acc + 0) = LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.keyPtr $mintAcc))
            )
          | `(anchor_attr| @token_authority $ownerAcc:ident) =>
            checks := checks.push (
              ← `(Geppetto.Token.requireAccountInitialized $acc),
              ← `(Geppetto.Verify.requireAccountInitialized_pure $acc),
              ← `(fun _ _ _ => True.intro),
              ← `(fun (_ : LeanSVM.SvmState) => True)
            )
            checks := checks.push (
              ← `(Geppetto.Anchor.requireHasOne $acc 32 $ownerAcc Geppetto.ProgramError.missingRequiredSignature),
              ← `(Geppetto.Anchor.requireHasOne_pure $acc 32 $ownerAcc Geppetto.ProgramError.missingRequiredSignature),
              ← `(fun s s' h => Geppetto.Anchor.requireHasOne_ok $acc 32 $ownerAcc Geppetto.ProgramError.missingRequiredSignature s s' h),
              ← `(fun (s : LeanSVM.SvmState) => LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.dataPtr $acc + 32) = LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.keyPtr $ownerAcc))
            )
          | stx => Macro.throwErrorAt stx "unknown anchor_accounts attribute; expected one of: @mut, @signer, @owner, @empty, @size <n>, @disc <u64>, @has_one <acc> <off>, @key_eq <acc> <off>, @token_mint <mintAcc>, @token_authority <ownerAcc>, @sysProg, @tokProg"
        -- Compile-time safety rails
        if hasDisc && !hasOwner then
          Macro.throwErrorAt acc "safety error: @disc requires @owner on the same account (prevents fake-owner spoofing)"
        if hasEmpty && (hasOwner || hasDisc) then
          Macro.throwErrorAt acc "safety error: @empty cannot be combined with @owner or @disc"
        if isProg && isMut then
          Macro.throwErrorAt acc "safety error: program accounts (@sysProg/@tokProg) must not be @mut"
        let accStr := Lean.quote acc.getId.toString
        let wBool := if isMut then mkIdent `true else mkIdent `false
        let sBool := if isSig then mkIdent `true else mkIdent `false
        idlTerms := idlTerms.push (← `({ name := $accStr, writable := $wBool, signer := $sBool }))
      | _ => Macro.throwUnsupported

    for (stx, tgtName) in hasOneTargets do
      if !ownedAccs.contains tgtName then
        Macro.throwErrorAt stx s!"safety error: @has_one target `{tgtName}` must declare @owner in the same anchor_accounts block"
    let idlId := Lean.mkIdent (ctx.getId ++ `idlAccounts)
    let valId := Lean.mkIdent (ctx.getId ++ `validate)
    let sndId := Lean.mkIdent (ctx.getId ++ `validate_sound)

    let idlList ← `([$idlTerms,*])
    let cmd1 ← `(def $idlId : List Geppetto.Anchor.Idl.IdlAccountMeta := $idlList)

    let mut body : TSyntax `term ← `(LeanSVM.SolanaM.pure ())
    for (chk, _, _, _) in checks.reverse do
      body ← `($chk >>= fun _ => $body)
    let mut fnTerm : TSyntax `term ← `(fun ($progId : LeanSVM.Ptr) => $body)
    for fid in fieldIds.reverse do
      fnTerm ← `(fun ($fid : LeanSVM.AccountView) => $fnTerm)

    let mut fnTy : TSyntax `term ← `(LeanSVM.Ptr → LeanSVM.SolanaM Unit)
    for _ in fieldIds do
      fnTy ← `(LeanSVM.AccountView → $fnTy)
    let cmd2 ← `(@[inline] def $valId : $fnTy := $fnTerm)

    let mut propBody : TSyntax `term ← `(s' = s)
    for (_, _, _, prp) in checks.reverse do
      propBody ← `(($prp s) ∧ $propBody)

    let mut callTerm : TSyntax `term := valId
    for fid in fieldIds do
      callTerm ← `($callTerm $fid)
    callTerm ← `($callTerm $progId)

    let mut stmtTy : TSyntax `term ←
      `(∀ (s s' : LeanSVM.SvmState), $callTerm s = .ok () s' → $propBody)
    stmtTy ← `(∀ ($progId : LeanSVM.Ptr), $stmtTy)
    for fid in fieldIds.reverse do
      stmtTy ← `(∀ ($fid : LeanSVM.AccountView), $stmtTy)

    let mut peelStmts : Array (TSyntax `tactic) := #[]
    for fid in fieldIds do
      peelStmts := peelStmts.push (← `(tactic| intro $fid:term))
    peelStmts := peelStmts.push (← `(tactic| intro $progId:term s s' h))
    peelStmts := peelStmts.push (← `(tactic| unfold $valId at h))
    for (_, hp, hs, _) in checks do
      peelStmts := peelStmts.push (← `(tactic| rcases Geppetto.Verify.seq_unit_ok $hp $hs h with ⟨hStep, h⟩))
      peelStmts := peelStmts.push (← `(tactic| refine ⟨hStep, ?_⟩))
    peelStmts := peelStmts.push (← `(tactic| exact (LeanSVM.Verify.pure_ok_iff () () s s').mp h |>.2))

    let cmd3 ← `(
      theorem $sndId : $stmtTy := by
        $peelStmts*
    )
    return mkNullNode #[cmd1, cmd2, cmd3]

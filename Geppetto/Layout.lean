/-
  Geppetto.Layout
  Zero-copy `account_struct` macro for Solana account state layouts.
  Declaring an account layout once auto-generates:
    - `<Name>.SIZE : UInt64` (exact packed byte length)
    - `<Name>.DISC : UInt64` (when `(disc := ...)` is provided, occupying bytes `[0..8)`)
    - `<Name>.off_<field> : UInt64` (compile-time byte offset)
    - `<Name>.read_<field>` / `<Name>.write_<field>` (typed `@[inline]` zero-copy accessors)
    - `<Name>.ptr_<field>` (for `pubkey` fields: `AccountView.dataPtr acc + off`)
    - `<Name>.idlFields` (and `<Name>.idlAccount` when `(disc := ...)` is provided)
-/
import Lean
import LeanSVM
import Geppetto.Anchor.Idl

namespace Geppetto.Layout

open Lean LeanSVM

declare_syntax_cat layout_ty
syntax "u8"     : layout_ty
syntax "u16"    : layout_ty
syntax "u32"    : layout_ty
syntax "u64"    : layout_ty
syntax "pubkey" : layout_ty

declare_syntax_cat layout_field
syntax ident ":" layout_ty : layout_field

syntax "account_struct " ident ("(" "@disc" term ")")? " where" (ppLine layout_field)+ : command

macro_rules
  | `(account_struct $name:ident $[(@disc $discTerm:term)]? where $fields:layout_field*) => do
    let mut cmds : Array (TSyntax `command) := #[]
    let mut offset : Nat := match discTerm with
      | some _ => 8
      | none   => 0
    let mut idlFieldTerms : Array (TSyntax `term) := #[]

    if let some d := discTerm then
      let discId := Lean.mkIdent (name.getId ++ `DISC)
      let offDiscId := Lean.mkIdent (name.getId ++ `off_disc)
      cmds := cmds.push (← `(abbrev $discId : UInt64 := $d))
      cmds := cmds.push (← `(abbrev $offDiscId : UInt64 := 0))

    for f in fields do
      match f with
      | `(layout_field| $fid:ident : $ty:layout_ty) =>
        let fname := fid.getId.toString
        let offId := Lean.mkIdent (name.getId ++ Name.mkSimple ("off_" ++ fname))
        let offLit := Syntax.mkNumLit (toString offset)
        cmds := cmds.push (← `(abbrev $offId : UInt64 := $offLit))

        let fnameLit := Lean.quote fname
        match ty with
        | `(layout_ty| u8) =>
          let rId := Lean.mkIdent (name.getId ++ Name.mkSimple ("read_" ++ fname))
          let wId := Lean.mkIdent (name.getId ++ Name.mkSimple ("write_" ++ fname))
          cmds := cmds.push (← `(@[inline] def $rId (acc : LeanSVM.AccountView) : LeanSVM.SolanaM UInt8 :=
            LeanSVM.AccountView.readDataU8 acc $offId))
          cmds := cmds.push (← `(@[inline] def $wId (acc : LeanSVM.AccountView) (v : UInt8) : LeanSVM.SolanaM Unit :=
            LeanSVM.AccountView.writeDataU8 acc $offId v))
          idlFieldTerms := idlFieldTerms.push (← `({ name := $fnameLit, ty := Geppetto.Anchor.Idl.IdlType.u8 }))
          offset := offset + 1
        | `(layout_ty| u16) =>
          let rId := Lean.mkIdent (name.getId ++ Name.mkSimple ("read_" ++ fname))
          let wId := Lean.mkIdent (name.getId ++ Name.mkSimple ("write_" ++ fname))
          cmds := cmds.push (← `(@[inline] def $rId (acc : LeanSVM.AccountView) : LeanSVM.SolanaM UInt16 :=
            LeanSVM.rawLoadU16 (LeanSVM.AccountView.dataPtr acc + $offId)))
          cmds := cmds.push (← `(@[inline] def $wId (acc : LeanSVM.AccountView) (v : UInt16) : LeanSVM.SolanaM Unit :=
            LeanSVM.rawStoreU16 (LeanSVM.AccountView.dataPtr acc + $offId) v))
          idlFieldTerms := idlFieldTerms.push (← `({ name := $fnameLit, ty := Geppetto.Anchor.Idl.IdlType.u16 }))
          offset := offset + 2
        | `(layout_ty| u32) =>
          let rId := Lean.mkIdent (name.getId ++ Name.mkSimple ("read_" ++ fname))
          let wId := Lean.mkIdent (name.getId ++ Name.mkSimple ("write_" ++ fname))
          cmds := cmds.push (← `(@[inline] def $rId (acc : LeanSVM.AccountView) : LeanSVM.SolanaM UInt32 :=
            LeanSVM.rawLoadU32 (LeanSVM.AccountView.dataPtr acc + $offId)))
          cmds := cmds.push (← `(@[inline] def $wId (acc : LeanSVM.AccountView) (v : UInt32) : LeanSVM.SolanaM Unit :=
            LeanSVM.rawStoreU32 (LeanSVM.AccountView.dataPtr acc + $offId) v))
          idlFieldTerms := idlFieldTerms.push (← `({ name := $fnameLit, ty := Geppetto.Anchor.Idl.IdlType.u32 }))
          offset := offset + 4
        | `(layout_ty| u64) =>
          let rId := Lean.mkIdent (name.getId ++ Name.mkSimple ("read_" ++ fname))
          let wId := Lean.mkIdent (name.getId ++ Name.mkSimple ("write_" ++ fname))
          cmds := cmds.push (← `(@[inline] def $rId (acc : LeanSVM.AccountView) : LeanSVM.SolanaM UInt64 :=
            LeanSVM.AccountView.readDataU64 acc $offId))
          cmds := cmds.push (← `(@[inline] def $wId (acc : LeanSVM.AccountView) (v : UInt64) : LeanSVM.SolanaM Unit :=
            LeanSVM.AccountView.writeDataU64 acc $offId v))
          idlFieldTerms := idlFieldTerms.push (← `({ name := $fnameLit, ty := Geppetto.Anchor.Idl.IdlType.u64 }))
          offset := offset + 8
        | `(layout_ty| pubkey) =>
          let pId := Lean.mkIdent (name.getId ++ Name.mkSimple ("ptr_" ++ fname))
          let wId := Lean.mkIdent (name.getId ++ Name.mkSimple ("write_" ++ fname))
          cmds := cmds.push (← `(abbrev $pId (acc : LeanSVM.AccountView) : LeanSVM.Ptr :=
            LeanSVM.AccountView.dataPtr acc + $offId))
          cmds := cmds.push (← `(@[inline] def $wId (acc : LeanSVM.AccountView) (srcKeyPtr : LeanSVM.Ptr) : LeanSVM.SolanaM Unit :=
            LeanSVM.pubkeyCopy (LeanSVM.AccountView.dataPtr acc + $offId) srcKeyPtr))
          idlFieldTerms := idlFieldTerms.push (← `({ name := $fnameLit, ty := Geppetto.Anchor.Idl.IdlType.pubkey }))
          offset := offset + 32
        | stx => Macro.throwErrorAt stx "unsupported account_struct field type; expected one of: u8, u16, u32, u64, pubkey"
      | _ => Macro.throwUnsupported

    let sizeId := Lean.mkIdent (name.getId ++ `SIZE)
    let sizeLit := Syntax.mkNumLit (toString offset)
    cmds := cmds.push (← `(abbrev $sizeId : UInt64 := $sizeLit))

    let idlFieldsId := Lean.mkIdent (name.getId ++ `idlFields)
    let idlFieldsList ← `([$idlFieldTerms,*])
    cmds := cmds.push (← `(def $idlFieldsId : List Geppetto.Anchor.Idl.IdlField := $idlFieldsList))

    if discTerm.isSome then
      let discId := Lean.mkIdent (name.getId ++ `DISC)
      let idlAccId := Lean.mkIdent (name.getId ++ `idlAccount)
      let accNameLit := Lean.quote name.getId.toString
      cmds := cmds.push (← `(def $idlAccId : Geppetto.Anchor.Idl.IdlAccountDef :=
        { name := $accNameLit
          discriminator := Geppetto.Anchor.Idl.u64ToDiscBytes $discId
          fields := $idlFieldsId }))

    return mkNullNode cmds

end Geppetto.Layout

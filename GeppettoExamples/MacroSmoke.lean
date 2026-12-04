/-
  GeppettoExamples.MacroSmoke
  Downstream compile-time regression fixture exercising every public Geppetto macro
  (`account_struct`, `parse_accounts`, `anchor_init_ctx`, `anchor_update_ctx`,
  `anchor_accounts` with `@key_eq`, `@token_mint`, `@token_authority`, `@has_one`, `@tokProg`).
-/
import Geppetto
import Geppetto.Anchor

namespace GeppettoExamples.MacroSmoke

open LeanSVM
open Geppetto

account_struct SmokeState (@disc (anchor_acc_disc! "SmokeState")) where
  authority : pubkey
  vault     : pubkey
  amount    : u64

anchor_init_ctx SmokeInit (state, authority, SmokeState.SIZE)

anchor_update_ctx SmokeUpdate (state, authority, SmokeState.SIZE, SmokeState.DISC, SmokeState.off_authority)

anchor_accounts SmokeSchema (progId) where
  state     : [@mut, @owner, @size SmokeState.SIZE, @disc SmokeState.DISC]
  authority : [@signer, @has_one state SmokeState.off_authority]
  mint      : []
  vault     : [@mut, @key_eq state SmokeState.off_vault, @token_mint mint, @token_authority state]
  tokProg   : [@tokProg]

def parseSmoke (input : Ptr) : SolanaM Unit := do
  parse_accounts input => [a0, a1, a2]
  let _ ← Geppetto.Safe.checkSigner a0
  let _ ← Geppetto.Safe.checkWritable a1
  let _ ← Geppetto.Safe.checkWritable a2
  pure ()

end GeppettoExamples.MacroSmoke

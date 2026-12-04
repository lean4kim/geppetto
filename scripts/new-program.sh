#!/usr/bin/env bash
set -euo pipefail

if [ $# -lt 1 ]; then
  echo "Usage: $0 <ProgramName>"
  exit 1
fi

NAME="$1"
DIR="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$DIR/GeppettoExamples/${NAME}.lean"

if [ -f "$OUT" ]; then
  echo "Error: $OUT already exists"
  exit 1
fi

cat > "$OUT" <<LEAN_EOF
/-
  GeppettoExamples.${NAME}
  Zero-heap Solana program using Geppetto's account_struct, anchor_accounts, and anchor_dispatch.
-/
import Geppetto
import Geppetto.Anchor

namespace GeppettoExamples.${NAME}

open LeanSVM
open Geppetto
open Geppetto.Anchor.Idl

account_struct ${NAME}State (@disc (anchor_acc_disc! "${NAME}State")) where
  value     : u64
  authority : pubkey

anchor_accounts UpdateCtx (progId) where
  state     : [@mut, @owner, @size ${NAME}State.SIZE, @disc ${NAME}State.DISC]
  authority : [@signer, @has_one state ${NAME}State.off_authority]

@[noinline] def handleUpdate (input progId : Ptr) (payloadPtr payloadLen : UInt64) :
    SolanaM Unit := do
  let (state, authority, _ix, _) ←
    Input.parseStrict2 input ProgramError.invalidAccountData
  UpdateCtx.validate state authority progId
  let (val, _) ← Geppetto.Slice.readU64 payloadPtr payloadLen 0
  ${NAME}State.write_value state val

anchor_dispatch entrypoint where
  anchor_ix_disc! "update" => handleUpdate

end GeppettoExamples.${NAME}
LEAN_EOF

echo "Created $OUT"
echo "Next:"
echo "  1. Fast typecheck: make check-file FILE=GeppettoExamples/${NAME}.lean"
echo "  2. Import GeppettoExamples.${NAME} in GeppettoExamples.lean"
echo "  3. Build sBPF .so: make example MODULE=${NAME} OUT=${NAME}.so"

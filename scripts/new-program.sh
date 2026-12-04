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

cat > "$OUT" <<EOF
/-
  GeppettoExamples.${NAME}
  Zero-heap Pinocchio-style Solana program in Geppetto.
-/
import Geppetto

namespace GeppettoExamples.${NAME}

open LeanSVM
open Geppetto

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_numAccs, _cursor, ixPtr, ixLen, _progId) ← Geppetto.Entrypoint.lazyHeader input
  let (tag, _payloadPtr, _payloadLen) ← Geppetto.Entrypoint.splitTag1 ixPtr ixLen
  if tag == 0 then
    Geppetto.Log.msg "${NAME}: ok"
  else
    Geppetto.fail ProgramError.invalidInstructionData

end GeppettoExamples.${NAME}
EOF

echo "Created $OUT"
echo "Next:"
echo "  1. Import GeppettoExamples.${NAME} in GeppettoExamples.lean"
echo "  2. Build .so: make example MODULE=${NAME} OUT=${NAME}.so"

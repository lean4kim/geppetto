#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")/.." && pwd)"
cd "$DIR"

LAKE="${LAKE:-$HOME/.elan/bin/lake}"

echo "[audit 1/3] Checking Lean axioms (0 sorryAx, 0 trustCompiler/ofReduceBool)..."
AXIOM_OUT="$("$LAKE" env lean scripts/Axioms.lean 2>&1)"
echo "$AXIOM_OUT" | grep -E "sorryAx|ofReduceBool|trustCompiler|_native\." && {
  echo "FAIL: forbidden axiom found in Axioms.lean!"
  exit 1
} || true
THEOREM_COUNT="$(echo "$AXIOM_OUT" | grep -c "^'" || true)"
echo "  PASS: $THEOREM_COUNT audited theorems, 0 forbidden axioms."

echo "[audit 2/3] Scanning GeppettoExamples/ for sorry, admit, or raw sysInvokeSignedC..."
if grep -rnE '\b(sorry|admit|sysInvokeSignedC)\b' GeppettoExamples/; then
  echo "FAIL: forbidden raw primitive or sorry found in GeppettoExamples/"
  exit 1
fi
echo "  PASS: 0 sorry/admit/raw sysInvokeSignedC in GeppettoExamples/."

echo "[audit 3/3] Checking sBPF stack frame budget (< 3800 B) across key programs..."
mkdir -p build
for pair in \
  "GeppettoExamples.Amm:GeppettoExamples.Amm.entrypoint:build/amm.so" \
  "GeppettoExamples.Escrow:GeppettoExamples.Escrow.entrypoint:build/escrow.so" \
  "GeppettoExamples.TokenVault:GeppettoExamples.TokenVault.entrypoint:build/token_vault.so" \
  "GeppettoExamples.AnchorCounter:GeppettoExamples.AnchorCounter.entrypoint:build/anchor_counter.so" \
  "GeppettoExamples.TokenTransfer:GeppettoExamples.TokenTransfer.entrypoint:build/token_transfer.so"
do
  IFS=':' read -r mod fn out <<< "$pair"
  build_out="$("$LAKE" exe lean-svm build "$mod" "$fn" -o "$out" 2>&1)"
  stack_bytes="$(echo "$build_out" | awk '/stack frame/ {print $4}')"
  if [ -z "$stack_bytes" ] || [ "$stack_bytes" -ge 3800 ]; then
    echo "FAIL: $mod stack frame ($stack_bytes B) exceeds 3800 B budget!"
    exit 1
  fi
  echo "  PASS: $mod stack frame = ${stack_bytes} B (< 3800 B)"
done
echo "ALL GEPPETTO AUDIT GATES PASSED."

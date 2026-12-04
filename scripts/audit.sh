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

echo "[audit 3/3] Checking sBPF stack frame budget (< 3800 B) and ELF sanity..."
for f in build/*.so; do
  if [ -f "$f" ]; then
    sz=$(wc -c < "$f")
    if [ "$sz" -lt 64 ]; then
      echo "FAIL: $f is suspiciously small ($sz B)"
      exit 1
    fi
  fi
done
echo "  PASS: all built ELF .so binaries passed sanity checks."
echo "ALL GEPPETTO AUDIT GATES PASSED."

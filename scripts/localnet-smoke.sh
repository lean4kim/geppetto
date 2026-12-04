#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

if ! command -v solana-test-validator >/dev/null 2>&1 || ! command -v solana >/dev/null 2>&1; then
  echo "error: solana-test-validator and solana CLI are required for localnet-smoke." >&2
  exit 1
fi

LEDGER_DIR="$(mktemp -d)"
VAL_PID=""
cleanup() {
  if [[ -n "$VAL_PID" ]]; then
    kill "$VAL_PID" >/dev/null 2>&1 || true
    wait "$VAL_PID" >/dev/null 2>&1 || true
  fi
  rm -rf "$LEDGER_DIR"
}
trap cleanup EXIT

echo "[localnet-smoke] Starting solana-test-validator..."
solana-test-validator --ledger "$LEDGER_DIR" --reset --quiet &
VAL_PID=$!

for _ in $(seq 1 30); do
  if solana --url http://127.0.0.1:8899 cluster-version >/dev/null 2>&1; then
    break
  fi
  sleep 1
done

solana --url http://127.0.0.1:8899 cluster-version

KEYPAIR="$LEDGER_DIR/id.json"
solana-keygen new --no-bip39-passphrase --silent --outfile "$KEYPAIR"
solana --url http://127.0.0.1:8899 --keypair "$KEYPAIR" airdrop 10

for so in build/hello_solana.so build/counter.so; do
  echo "[localnet-smoke] Deploying $so..."
  PROG_ID="$(solana --url http://127.0.0.1:8899 --keypair "$KEYPAIR" program deploy "$so" --output json | python3 -c 'import sys,json; print(json.load(sys.stdin)["programId"])')"
  solana --url http://127.0.0.1:8899 program show "$PROG_ID"
  echo "[localnet-smoke] Verified $so -> $PROG_ID"
done

echo "[localnet-smoke] PASS"

#!/usr/bin/env bash
# Replay the sealed requirements, portable model and fetched ARM64 entry and return paths.
# Usage: replay_app_pending.sh FV_ROOT LEAN_BIN_DIRECTORY
set -euo pipefail
root=$(cd "$1" && pwd)
lean_bin=$(cd "$2" && pwd)
candidate=$(cd "$(dirname "$0")/../.." && pwd)
seal="$root/trusted/app-pending-expected-e5140dd/source.tar"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PATH="$lean_bin:$PATH"
export LEAN_PATH="$work/oleans:$root/trusted/put24-arm64-f237434/oleans"
mkdir -p "$work/source" "$work/oleans"/{Expected,Reference,Models,Proofs}
printf '%s  %s\n' fcd0e2e5353b86df1d57a1a339f3742d80bd4f6903c04baa692d6f3aea63f891 "$seal" |
  sha256sum -c -
tar -xf "$seal" -C "$work/source"
cd "$work/source/lean"
for module in Reference/QuicAppPending Expected/QuicAppPending; do
  lean -DwarningAsError=true -o "$work/oleans/$module.olean" "$module.lean"
done
cd "$candidate/lean"
for module in Models/QuicAppPending Models/QuicAppPendingLinked Proofs/QuicAppPending \
  Proofs/QuicAppPendingARM64Exit Proofs/QuicAppPendingARM64Execution \
  Proofs/QuicAppPendingARM64Run; do
  lean -DwarningAsError=true -o "$work/oleans/$module.olean" "$module.lean"
done
cd "$candidate"
lean -DwarningAsError=true -o "$work/oleans/QuicAppPendingReferenceVectors.olean" \
  tests/verification/lean/QuicAppPendingReferenceVectors.lean
leanchecker --fresh QuicAppPendingReferenceVectors
leanchecker --fresh Proofs.QuicAppPending
leanchecker --fresh Proofs.QuicAppPendingARM64Exit
leanchecker --fresh Proofs.QuicAppPendingARM64Execution
leanchecker --fresh Proofs.QuicAppPendingARM64Run
export LEAN_PATH="$work/oleans:$root/trusted/put24-x86-3a1ce9d/oleans"
lean -DwarningAsError=true -o "$work/oleans/Proofs/QuicAppPendingX86_64Decode.olean" \
  lean/Proofs/QuicAppPendingX86_64Decode.lean
leanchecker --fresh Proofs.QuicAppPendingX86_64Decode
export LEAN_PATH="$work/oleans:$root/trusted/put24-riscv64-4d891dd/oleans"
cd "$candidate/lean"
for module in Models/RISCV64LinuxRAM Proofs/RISCV64LinuxRAM Proofs/QuicAppPendingRISCV64Decode; do
  lean -DwarningAsError=true -o "$work/oleans/$module.olean" "$module.lean"
done
leanchecker --fresh Proofs.QuicAppPendingRISCV64Decode

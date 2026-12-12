#!/usr/bin/env bash
# Replay the sealed requirements and linked application-pending proofs.
# Usage: replay_app_pending.sh FV_ROOT LEAN_BIN_DIRECTORY
set -euo pipefail
root=$(cd "$1" && pwd)
lean_bin=$(cd "$2" && pwd)
candidate=$(cd "$(dirname "$0")/../.." && pwd)
seal="$root/trusted/app-pending-expected-26c598a/source.tar"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PATH="$lean_bin:$PATH"
export LEAN_PATH="$work/oleans:$root/trusted/put24-arm64-f237434/oleans"
mkdir -p "$work/source" "$work/oleans"/{Expected,Reference,Models,Proofs}
printf '%s  %s\n' 234a4b1c36a1d414629596c15385af46a8a11da72ad3dab406c975b3601c1bd0 "$seal" |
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
cat > "$work/LinkedBytes.lean" <<'LEAN'
import Models.QuicAppPendingLinked
open Quic.AppPending.Linked
#eval IO.FS.writeBinFile "arm64.bin" ⟨arm64.toArray⟩
#eval IO.FS.writeBinFile "x86_64.bin" ⟨x86_64.toArray⟩
#eval IO.FS.writeBinFile "riscv64-fetch.bin" ⟨riscv64.toArray⟩
LEAN
(
  cd "$work"
  lean LinkedBytes.lean
  images="$root/trusted/quic-app-pending-images-d3f3b9a"
  for os in linux macos windows; do
    cmp arm64.bin "$images/$os-arm64.bin"
    cmp x86_64.bin "$images/$os-x86_64.bin"
  done
  cmp riscv64-fetch.bin "$images/linux-riscv64-fetch.bin"
  head -c "$(wc -c < "$images/linux-riscv64.bin")" riscv64-fetch.bin | cmp - "$images/linux-riscv64.bin"
  printf 'PASS all seven linked leaf byte comparisons\n'
)
leanchecker --fresh Expected.QuicAppPending
leanchecker --fresh QuicAppPendingReferenceVectors
leanchecker --fresh Proofs.QuicAppPending
leanchecker --fresh Proofs.QuicAppPendingARM64Exit
leanchecker --fresh Proofs.QuicAppPendingARM64Execution
leanchecker --fresh Proofs.QuicAppPendingARM64Run
export LEAN_PATH="$work/oleans:$root/trusted/put24-x86-3a1ce9d/oleans"
lean -DwarningAsError=true -o "$work/oleans/Proofs/QuicAppPendingX86_64Decode.olean" \
  lean/Proofs/QuicAppPendingX86_64Decode.lean
lean -DwarningAsError=true -o "$work/oleans/Proofs/QuicAppPendingX86_64Execution.olean" \
  lean/Proofs/QuicAppPendingX86_64Execution.lean
lean -DwarningAsError=true -o "$work/oleans/Proofs/QuicAppPendingX86_64Run.olean" \
  lean/Proofs/QuicAppPendingX86_64Run.lean
leanchecker --fresh Proofs.QuicAppPendingX86_64Decode
leanchecker --fresh Proofs.QuicAppPendingX86_64Execution
leanchecker --fresh Proofs.QuicAppPendingX86_64Run
export LEAN_PATH="$work/oleans:$root/trusted/put24-riscv64-4d891dd/oleans"
cd "$candidate/lean"
for module in Models/RISCV64LinuxRAM Proofs/RISCV64LinuxRAM \
  Models/RISCV64StableRAM Models/RISCV64WordRAM Proofs/RISCV64StableRAM \
  Proofs/RISCV64WordRAM Proofs/QuicAppPendingRISCV64Decode Proofs/QuicAppPendingRISCV64Exit \
  Proofs/QuicAppPendingRISCV64Body Proofs/QuicAppPendingRISCV64Slot \
  Proofs/QuicAppPendingRISCV64Run Proofs/QuicAppPendingRISCV64Portable; do
  lean -DwarningAsError=true -o "$work/oleans/$module.olean" "$module.lean"
done
leanchecker --fresh Proofs.QuicAppPendingRISCV64Decode
leanchecker --fresh Proofs.QuicAppPendingRISCV64Exit
leanchecker --fresh Proofs.QuicAppPendingRISCV64Body
leanchecker --fresh Proofs.QuicAppPendingRISCV64Slot
leanchecker --fresh Proofs.QuicAppPendingRISCV64Run
leanchecker --fresh Proofs.QuicAppPendingRISCV64Portable

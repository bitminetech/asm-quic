#!/usr/bin/env bash
# Replay the sealed requirements and linked application-pending proofs.
# Usage: replay_app_pending.sh FV_ROOT LEAN_BIN_DIRECTORY
set -euo pipefail
root=$(cd "$1" && pwd)
lean_bin=$(cd "$2" && pwd)
candidate=$(cd "$(dirname "$0")/../.." && pwd)
seal="$root/trusted/app-pending-all-adf42c6/source.tar"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PATH="$lean_bin:$PATH"
export LEAN_PATH="$work/oleans:$root/trusted/put24-arm64-f237434/oleans"
mkdir -p "$work/source" "$work/oleans"/{Expected,Reference,Models,Proofs}
printf '%s  %s\n' 6264329f18eeefc566d4d0852b6906d0379e7870ab5ca3697368c9d0ef0c41f7 "$seal" |
  sha256sum -c -
tar -xf "$seal" -C "$work/source"
compile() {
  for module in "$@"; do
    timeout 180s lean -M 6000 --trust=0 -DwarningAsError=true -o "$work/oleans/$module.olean" "$module.lean"
  done
}
check() {
  for module in "$@"; do
    timeout 300s leanchecker --fresh "$module"
  done
}
check_riscv64() {
  export LEAN_PATH="$work/oleans:$root/trusted/put24-riscv64-4d891dd/oleans"
  cd "$work/source/lean"
  compile Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM \
    Models/QuicAppPendingRISCV64Decode Models/QuicAppPendingRISCV64Baseline \
    Expected/QuicAppPendingRISCV64Baseline
  cd "$candidate/lean"
  compile Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM \
    Proofs/QuicAppPendingRISCV64Decode Proofs/QuicAppPendingRISCV64Exit \
    Proofs/QuicAppPendingRISCV64Body Proofs/QuicAppPendingRISCV64Slot \
    Proofs/QuicAppPendingRISCV64Run Proofs/QuicAppPendingRISCV64Portable \
    Proofs/QuicAppPendingRISCV64Baseline Proofs/QuicAppPendingRISCV64PairedSites \
    Proofs/QuicAppPendingRISCV64Equal
  lean --trust=0 --run "$candidate/tests/runner/lean/CheckScoped.lean" \
    Proofs.QuicAppPendingRISCV64Equal Expected.QuicAppPendingRISCV64Baseline \
    Quic.AppPending.RISCV64.linux_equal Quic.Expected.AppPending.RISCV64.LinuxExpected
  check Expected.QuicAppPendingRISCV64Baseline Proofs.QuicAppPendingRISCV64Equal
  printf 'PASS fresh RV64 application-pending Equal kernel replay\n'
}
cd "$work/source/lean"
compile Proofs/Baseline Expected/QuicPut24Contract Reference/QuicAppPending \
  Expected/QuicAppPending Expected/QuicAppPendingBaseline Models/QuicAppPendingLinked \
  Models/QuicAppPendingARM64Baseline Expected/QuicAppPendingARM64Baseline
cd "$candidate/lean"
compile Models/QuicAppPending Proofs/QuicAppPending Proofs/QuicAppPendingBaseline
cd "$candidate"
lean --trust=0 -DwarningAsError=true -o "$work/oleans/QuicAppPendingReferenceVectors.olean" \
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
check Expected.QuicAppPending QuicAppPendingReferenceVectors Proofs.QuicAppPending
if [[ "${APP_PENDING_RISCV64_ONLY:-0}" == 1 ]]; then
  check_riscv64
  exit 0
fi
cd "$candidate/lean"
compile Proofs/QuicAppPendingARM64Exit Proofs/QuicAppPendingARM64Execution \
  Proofs/QuicAppPendingARM64Run Proofs/QuicAppPendingARM64Baseline \
  Proofs/QuicAppPendingARM64Scope Proofs/QuicAppPendingARM64Paired Proofs/QuicAppPendingARM64Equal
check Proofs.QuicAppPendingARM64Exit Proofs.QuicAppPendingARM64Execution Proofs.QuicAppPendingARM64Run
for claim in 'linux_equal LinuxExpected' 'macos_equal MacosExpected' 'windows_equal WindowsExpected'; do
  read -r theorem statement <<< "$claim"
  lean --trust=0 --run "$candidate/tests/runner/lean/CheckScoped.lean" \
    Proofs.QuicAppPendingARM64Equal Expected.QuicAppPendingARM64Baseline \
    "Quic.AppPending.ARM64.$theorem" "Quic.Expected.AppPending.ARM64.$statement"
done
check Expected.QuicAppPendingARM64Baseline Proofs.QuicAppPendingARM64Equal
printf 'PASS fresh ARM64 application-pending Equal kernel replay\n'
if [[ "${APP_PENDING_ARM64_ONLY:-0}" == 1 ]]; then
  exit 0
fi
export LEAN_PATH="$work/oleans:$root/trusted/put24-x86-3a1ce9d/oleans"
cd "$work/source/lean"
compile Models/QuicAppPendingX86_64Decode Models/QuicAppPendingX86_64Baseline \
  Expected/QuicAppPendingX86_64Baseline
cd "$candidate/lean"
compile Proofs/QuicAppPendingX86_64Decode Proofs/QuicAppPendingX86_64Execution \
  Proofs/QuicAppPendingX86_64Run Proofs/QuicAppPendingX86_64Fetch \
  Proofs/QuicAppPendingX86_64Quiet Proofs/QuicAppPendingX86_64Baseline \
  Proofs/QuicAppPendingX86_64Scope Proofs/QuicAppPendingX86_64PairedSites \
  Proofs/QuicAppPendingX86_64Paired Proofs/QuicAppPendingX86_64Equal
for claim in 'linux_equal LinuxExpected' 'macos_equal MacosExpected' 'windows_equal WindowsExpected'; do
  read -r theorem statement <<< "$claim"
  lean --trust=0 --run "$candidate/tests/runner/lean/CheckScoped.lean" \
    Proofs.QuicAppPendingX86_64Equal Expected.QuicAppPendingX86_64Baseline \
    "Quic.AppPending.X86_64.$theorem" "Quic.Expected.AppPending.X86_64.$statement"
done
check Expected.QuicAppPendingX86_64Baseline Proofs.QuicAppPendingX86_64Equal
printf 'PASS fresh x86-64 application-pending Equal kernel replay\n'
check_riscv64

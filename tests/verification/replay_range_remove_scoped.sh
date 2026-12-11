#!/usr/bin/env bash
# Development replay of the reference and ARM64 fetched call.
# The operator supplies the independent artifact and semantic seals.
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(cd -- "$1" && pwd)
lean_bin=$(cd -- "$2" && pwd)
export PATH="$lean_bin:/usr/bin:/bin"
fresh=$(mktemp -d "${TMPDIR:-/tmp}/range-remove-scoped.XXXXXXXX")
printf 'Replay directory %s\n' "$fresh"
closure="$trusted/range-remove-arm64-trace-f961ac5/source.tar"
printf '%s  %s\n' \
  f90291ee58bd905e5945898f9db45a79892b4ad7185619ffd121ea6c63f61b2d "$closure" \
  97bdd0a14424b26b42afe569ea485eb11b0d6e5a91685d5aaf38d935cfa35c3c "$trusted/range-remove-images-702a758/arm64.bin" | sha256sum -c
tar -xf "$closure" -C "$fresh"
mkdir -p "$fresh"/oleans/{Reference,Expected,Models,Proofs}
mkdir -p "$fresh/lean/Proofs"
cp "$repo"/lean/Proofs/QuicRangeRemove{Reference,ARM64Steps,ARM64Iteration,ARM64Exit,ARM64Entry,ARM64Call,ARM64Bytes}.lean "$fresh/lean/Proofs/"
export LEAN_PATH="$fresh/oleans:$trusted/put24-arm64-f237434/oleans"
cd "$fresh/lean"
for mod in Reference/QuicRangeRemove Expected/QuicRangeRemoveContract \
    Models/QuicRangeRemoveARM64 Expected/QuicRangeRemoveARM64Iteration Expected/QuicRangeRemoveARM64Exit \
    Expected/QuicRangeRemoveARM64Entry Expected/QuicRangeRemoveARM64Call Expected/QuicRangeRemoveARM64Bytes Expected/QuicRangeRemoveARM64Trace \
    Proofs/QuicRangeRemoveReference Proofs/QuicRangeRemoveARM64Steps Proofs/QuicRangeRemoveARM64Iteration Proofs/QuicRangeRemoveARM64Exit \
    Proofs/QuicRangeRemoveARM64Entry Proofs/QuicRangeRemoveARM64Call Proofs/QuicRangeRemoveARM64Bytes; do
  "$lean_bin/lean" --trust=0 -s 262144 -o "$fresh/oleans/$mod.olean" "$mod.lean"
done
checker="$repo/tests/runner/lean/CheckScoped.lean"
audit() {
  "$lean_bin/lean" --trust=0 --run "$checker" "$@" | sed -n '/^PASS /p'
  "$lean_bin/leanchecker" "$1"
}
audit Proofs.QuicRangeRemoveReference Expected.QuicRangeRemoveContract \
  Quic.RangeRemove.loop_refines_reference Quic.RangeRemove.LoopExpected
audit Proofs.QuicRangeRemoveARM64Iteration Expected.QuicRangeRemoveARM64Iteration \
  Quic.RangeRemove.ARM64.iteration Quic.RangeRemove.ARM64.IterationExpected
audit Proofs.QuicRangeRemoveARM64Exit Expected.QuicRangeRemoveARM64Exit \
  Quic.RangeRemove.ARM64.exit Quic.RangeRemove.ARM64.ExitExpected
audit Proofs.QuicRangeRemoveARM64Entry Expected.QuicRangeRemoveARM64Entry \
  Quic.RangeRemove.ARM64.entry Quic.RangeRemove.ARM64.EntryExpected
audit Proofs.QuicRangeRemoveARM64Call Expected.QuicRangeRemoveARM64Call \
  Quic.RangeRemove.ARM64.call Quic.RangeRemove.ARM64.CallExpected
audit Proofs.QuicRangeRemoveARM64Bytes Expected.QuicRangeRemoveARM64Bytes \
  Quic.RangeRemove.ARM64.byte_bridge Quic.RangeRemove.ARM64.BytesExpected
audit Proofs.QuicRangeRemoveARM64Call Expected.QuicRangeRemoveARM64Trace \
  Quic.RangeRemove.ARM64.observed_trace Quic.RangeRemove.ARM64.ObservedTraceExpected
audit Proofs.QuicRangeRemoveARM64Call Expected.QuicRangeRemoveARM64Trace \
  Quic.RangeRemove.ARM64.call_traced Quic.RangeRemove.ARM64.CallTraceExpected
audit Proofs.QuicRangeRemoveARM64Exit Expected.QuicRangeRemoveARM64Trace \
  Quic.RangeRemove.ARM64.exit_traced Quic.RangeRemove.ARM64.ExitTraceExpected
audit Proofs.QuicRangeRemoveARM64Entry Expected.QuicRangeRemoveARM64Trace \
  Quic.RangeRemove.ARM64.entry_traced Quic.RangeRemove.ARM64.EntryTraceExpected
audit Proofs.QuicRangeRemoveARM64Iteration Expected.QuicRangeRemoveARM64Trace \
  Quic.RangeRemove.ARM64.iteration_traced Quic.RangeRemove.ARM64.IterationTraceExpected
cat > Image.lean <<'LEAN'
import Models.QuicRangeRemoveARM64
#eval IO.FS.writeBinFile "arm64.bin"
  ⟨((Quic.RangeRemove.ARM64.words.flatMap Arm64.Program.wordToBytesLE).map (fun b => UInt8.ofBitVec b)).toArray⟩
LEAN
"$lean_bin/lean" --trust=0 Image.lean
cmp arm64.bin "$trusted/range-remove-images-702a758/arm64.bin"
printf 'PASS ARM64 Lean image matches frozen linked leaf bytes\n'

source "$repo/tests/verification/range_remove_registration.sh"
range_remove_registration arm64 ARM64 ARM64

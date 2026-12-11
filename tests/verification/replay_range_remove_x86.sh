#!/usr/bin/env bash
# Development replay of the reference and x86-64 fetched call.
# The operator supplies the independent artifact and semantic seals.
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(cd -- "$1" && pwd)
lean_bin=$(cd -- "$2" && pwd)
export PATH="$lean_bin:/usr/bin:/bin"
fresh=$(mktemp -d "${TMPDIR:-/tmp}/range-remove-scoped.XXXXXXXX")
printf 'Replay directory %s\n' "$fresh"
closure="$trusted/range-remove-x86-trace-e0ee9f7/source.tar"
printf '%s  %s\n' \
  21a25675e35836a54e35415288ca0055feb7a6755fdd85894b3b373dd1f72f8b "$closure" \
  11099a41543f8e9af11ab77325227ea1dba7a3bfa419a0f83018c8032b5c20d7 "$trusted/range-remove-images-702a758/x86_64.bin" | sha256sum -c
tar -xf "$closure" -C "$fresh"
mkdir -p "$fresh"/oleans/{Reference,Expected,Models,Proofs}
mkdir -p "$fresh/lean/Proofs"
cp "$repo"/lean/Proofs/QuicRangeRemove{Reference,X86Iteration,X86Exit,X86Entry,X86Call,X86Bytes}.lean "$fresh/lean/Proofs/"
export LEAN_PATH="$fresh/oleans:$trusted/put24-x86-3a1ce9d/oleans"
cd "$fresh/lean"
for mod in Reference/QuicRangeRemove Expected/QuicRangeRemoveContract \
    Models/QuicRangeRemoveX86_64 Expected/QuicRangeRemoveX86Iteration Expected/QuicRangeRemoveX86Exit \
    Expected/QuicRangeRemoveX86Entry Expected/QuicRangeRemoveX86Call Expected/QuicRangeRemoveX86Bytes Expected/QuicRangeRemoveX86Trace \
    Proofs/QuicRangeRemoveReference Proofs/QuicRangeRemoveX86Iteration Proofs/QuicRangeRemoveX86Exit \
    Proofs/QuicRangeRemoveX86Entry Proofs/QuicRangeRemoveX86Call Proofs/QuicRangeRemoveX86Bytes; do
  "$lean_bin/lean" --trust=0 -s 262144 -o "$fresh/oleans/$mod.olean" "$mod.lean"
done
checker="$repo/tests/runner/lean/CheckScoped.lean"
audit() {
  "$lean_bin/lean" --trust=0 --run "$checker" "$@" | sed -n '/^PASS /p'
  "$lean_bin/leanchecker" "$1"
}
audit Proofs.QuicRangeRemoveReference Expected.QuicRangeRemoveContract \
  Quic.RangeRemove.loop_refines_reference Quic.RangeRemove.LoopExpected
audit Proofs.QuicRangeRemoveX86Iteration Expected.QuicRangeRemoveX86Iteration \
  Quic.RangeRemove.X86_64.iteration Quic.RangeRemove.X86_64.IterationExpected
audit Proofs.QuicRangeRemoveX86Exit Expected.QuicRangeRemoveX86Exit \
  Quic.RangeRemove.X86_64.exit Quic.RangeRemove.X86_64.ExitExpected
audit Proofs.QuicRangeRemoveX86Entry Expected.QuicRangeRemoveX86Entry \
  Quic.RangeRemove.X86_64.entry Quic.RangeRemove.X86_64.EntryExpected
audit Proofs.QuicRangeRemoveX86Call Expected.QuicRangeRemoveX86Call \
  Quic.RangeRemove.X86_64.call Quic.RangeRemove.X86_64.CallExpected
audit Proofs.QuicRangeRemoveX86Bytes Expected.QuicRangeRemoveX86Bytes \
  Quic.RangeRemove.X86_64.byte_bridge Quic.RangeRemove.X86_64.BytesExpected
audit Proofs.QuicRangeRemoveX86Call Expected.QuicRangeRemoveX86Trace \
  Quic.RangeRemove.X86_64.observed_trace Quic.RangeRemove.X86_64.ObservedTraceExpected
audit Proofs.QuicRangeRemoveX86Call Expected.QuicRangeRemoveX86Trace \
  Quic.RangeRemove.X86_64.call_traced Quic.RangeRemove.X86_64.CallTraceExpected
audit Proofs.QuicRangeRemoveX86Exit Expected.QuicRangeRemoveX86Trace \
  Quic.RangeRemove.X86_64.exit_traced Quic.RangeRemove.X86_64.ExitTraceExpected
audit Proofs.QuicRangeRemoveX86Entry Expected.QuicRangeRemoveX86Trace \
  Quic.RangeRemove.X86_64.entry_traced Quic.RangeRemove.X86_64.EntryTraceExpected
audit Proofs.QuicRangeRemoveX86Iteration Expected.QuicRangeRemoveX86Trace \
  Quic.RangeRemove.X86_64.iteration_traced Quic.RangeRemove.X86_64.IterationTraceExpected
cat > Image.lean <<'LEAN'
import Models.QuicRangeRemoveX86_64
#eval IO.FS.writeBinFile "x86_64.bin" ⟨Quic.RangeRemove.X86_64.image.toArray⟩
LEAN
"$lean_bin/lean" --trust=0 Image.lean
cmp x86_64.bin "$trusted/range-remove-images-702a758/x86_64.bin"
printf 'PASS x86-64 Lean image matches frozen linked leaf bytes\n'

source "$repo/tests/verification/range_remove_registration.sh"
range_remove_registration x86_64 X86 X86_64

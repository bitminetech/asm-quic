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
closure="$trusted/range-remove-x86-bytes-6cca9f0/source.tar"
printf '%s  %s\n' \
  38972965219f7a43ff6e21778b15f8556e5b48e645e1aa4ba3816c41a342b33c "$closure" \
  11099a41543f8e9af11ab77325227ea1dba7a3bfa419a0f83018c8032b5c20d7 "$trusted/range-remove-images-702a758/x86_64.bin" | sha256sum -c
tar -xf "$closure" -C "$fresh"
mkdir -p "$fresh"/oleans/{Reference,Expected,Models,Proofs}
mkdir -p "$fresh/lean/Proofs"
cp "$repo"/lean/Proofs/QuicRangeRemove{Reference,X86Iteration,X86Exit,X86Entry,X86Call,X86Bytes}.lean "$fresh/lean/Proofs/"
export LEAN_PATH="$fresh/oleans:$trusted/put24-x86-3a1ce9d/oleans"
cd "$fresh/lean"
for mod in Reference/QuicRangeRemove Expected/QuicRangeRemoveContract \
    Models/QuicRangeRemoveX86_64 Expected/QuicRangeRemoveX86Iteration Expected/QuicRangeRemoveX86Exit \
    Expected/QuicRangeRemoveX86Entry Expected/QuicRangeRemoveX86Call Expected/QuicRangeRemoveX86Bytes \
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
cat > Image.lean <<'LEAN'
import Models.QuicRangeRemoveX86_64
#eval IO.FS.writeBinFile "x86_64.bin" ⟨Quic.RangeRemove.X86_64.image.toArray⟩
LEAN
"$lean_bin/lean" --trust=0 Image.lean
cmp x86_64.bin "$trusted/range-remove-images-702a758/x86_64.bin"
printf 'PASS x86-64 Lean image matches frozen linked leaf bytes\n'

#!/usr/bin/env bash
# Compare the three reference theorems against the independently frozen contract.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd)
seal=$(realpath -- "$1")
bin=$(realpath -- "$2")
export PATH="$bin:/usr/bin:/bin"
work=$(realpath -- "$3")/reference-replay
work=$(mktemp -d "$work.XXXXXXXX")
printf 'Replay directory %s\n' "$work"
printf '%s  %s\n' 4b01bd9b4c8a903aacfa61bba822887ad5649755248138ddfcf23b137182e084 "$seal" | sha256sum -c
tar xf "$seal" -C "$work"
mkdir -p "$work/oleans/"{Reference,Expected,Proofs}
export LEAN_PATH="$work/oleans"
cd "$work/lean"
for module in Reference/QuicRangeInsert Expected/QuicRangeInsertContract; do
  "$bin/lean" --trust=0 -o "$LEAN_PATH/$module.olean" "$module.lean"
done
mkdir -p Proofs
cp "$root/lean/Proofs/QuicRangeInsertReference.lean" Proofs/
proof=Proofs.QuicRangeInsertReference
"$bin/lean" --trust=0 -o "$LEAN_PATH/Proofs/QuicRangeInsertReference.olean" \
  Proofs/QuicRangeInsertReference.lean
while read -r theorem expected; do
  "$bin/lean" --trust=0 --run "$root/tests/runner/lean/CheckScoped.lean" \
    "$proof" Expected.QuicRangeInsertContract "Quic.RangeInsert.$theorem" "Quic.RangeInsert.$expected" |
    sed -n '/^PASS /p'
done <<'THEOREMS'
loop_refines_reference LoopExpected
caller_index CallerIndexExpected
frame FrameExpected
THEOREMS
"$bin/leanchecker" --fresh "$proof"

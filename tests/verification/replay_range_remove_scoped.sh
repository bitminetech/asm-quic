#!/usr/bin/env bash
# Development replay of the reference and ARM64 loop iteration only.
# The operator supplies the independent artifact and semantic seals.
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(cd -- "$1" && pwd)
lean_bin=$(cd -- "$2" && pwd)
export PATH="$lean_bin:/usr/bin:/bin"
fresh=$(mktemp -d "${TMPDIR:-/tmp}/range-remove-scoped.XXXXXXXX")
printf 'Replay directory %s\n' "$fresh"
printf '%s  %s\n' \
  8bfb895e67db3a98054e264a6eb543ad4115df71d66170e4a2f244b947e99eb4 "$trusted/range-remove-reference-b755cda/source.tar" \
  70221336d4f7e7ac57350b517afcea28a3eb5140627f0f1530a0b7b424c77156 "$trusted/range-remove-arm64-iteration-fd1642c/source.tar" \
  5743ae8989cefff230b29ab9d59e22a90ef7f177d8188a57fcbd24fb088198ee "$trusted/range-remove-arm64-exit-52e64be/source.tar" \
  97bdd0a14424b26b42afe569ea485eb11b0d6e5a91685d5aaf38d935cfa35c3c "$trusted/range-remove-images-702a758/arm64.bin" | sha256sum -c
for seal in range-remove-reference-b755cda range-remove-arm64-iteration-fd1642c range-remove-arm64-exit-52e64be; do
  tar -xf "$trusted/$seal/source.tar" -C "$fresh"
done
mkdir -p "$fresh"/oleans/{Reference,Expected,Models,Proofs}
mkdir -p "$fresh/lean/Proofs"
cp "$repo"/lean/Proofs/QuicRangeRemove{Reference,ARM64Steps,ARM64Iteration,ARM64Exit}.lean "$fresh/lean/Proofs/"
export LEAN_PATH="$fresh/oleans:$trusted/put24-arm64-f237434/oleans"
cd "$fresh/lean"
for mod in Reference/QuicRangeRemove Expected/QuicRangeRemoveContract \
    Models/QuicRangeRemoveARM64 Expected/QuicRangeRemoveARM64Iteration Expected/QuicRangeRemoveARM64Exit \
    Proofs/QuicRangeRemoveReference Proofs/QuicRangeRemoveARM64Steps Proofs/QuicRangeRemoveARM64Iteration Proofs/QuicRangeRemoveARM64Exit; do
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
cat > Image.lean <<'LEAN'
import Models.QuicRangeRemoveARM64
#eval IO.FS.writeBinFile "arm64.bin"
  ⟨((Quic.RangeRemove.ARM64.words.flatMap Arm64.Program.wordToBytesLE).map (fun b => UInt8.ofBitVec b)).toArray⟩
LEAN
"$lean_bin/lean" --trust=0 Image.lean
cmp arm64.bin "$trusted/range-remove-images-702a758/arm64.bin"
printf 'PASS ARM64 Lean image matches frozen linked leaf bytes\n'

#!/usr/bin/env bash
# Development replay of the RISC-V linked image's fetch and decode claims.
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(cd -- "$1" && pwd)
lean_bin=$(cd -- "$2" && pwd)
export PATH="$lean_bin:/usr/bin:/bin"
fresh=$(mktemp -d "${TMPDIR:-/tmp}/range-remove-rv64.XXXXXXXX")
printf 'Replay directory %s\n' "$fresh"
closure="$trusted/range-remove-rv-fetch-0f3edc0/source.tar"
printf '%s  %s\n' \
  b74cceacb82534b212848e08853fb5f10d36c554e84c818956ae682a36c9e293 "$closure" \
  543b04c9aac2320e47e966c0cfde930369f5a74d2f123aaf40b5b76aa919ce25 "$trusted/range-remove-images-702a758/riscv64.bin" | sha256sum -c
tar -xf "$closure" -C "$fresh"
mkdir -p "$fresh"/oleans/{Expected,Models,Proofs} "$fresh/lean/Proofs"
cp "$repo"/lean/Proofs/{RISCV64LinuxRAM,QuicRangeRemoveRISCV64Decode,QuicRangeRemoveRISCV64Fetch}.lean "$fresh/lean/Proofs/"
export LEAN_PATH="$fresh/oleans:$trusted/put24-riscv64-4d891dd/oleans"
cd "$fresh/lean"
for mod in Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/QuicRangeRemoveRISCV64 \
    Expected/QuicRangeRemoveRISCV64Decode Expected/QuicRangeRemoveRISCV64Fetch \
    Proofs/RISCV64LinuxRAM Proofs/QuicRangeRemoveRISCV64Decode Proofs/QuicRangeRemoveRISCV64Fetch; do
  "$lean_bin/lean" --trust=0 -s 262144 -o "$fresh/oleans/$mod.olean" "$mod.lean"
done
checker="$repo/tests/runner/lean/CheckScoped.lean"
audit() {
  "$lean_bin/lean" --trust=0 --run "$checker" "Proofs.QuicRangeRemoveRISCV64$1" \
    "Expected.QuicRangeRemoveRISCV64$1" "Quic.RangeRemove.RISCV64.$2" "Quic.RangeRemove.RISCV64.$3" |
    sed -n '/^PASS /p'
}
audit Decode image_partition ImagePartitionExpected
audit Decode fetch_extent FetchExtentExpected
audit Decode decode_image DecodeExpected
audit Fetch fetch_decode FetchDecodeExpected
"$lean_bin/leanchecker" Proofs.QuicRangeRemoveRISCV64Decode
"$lean_bin/leanchecker" Proofs.QuicRangeRemoveRISCV64Fetch
cat > Image.lean <<'LEAN'
import Models.QuicRangeRemoveRISCV64
#eval IO.FS.writeBinFile "riscv64.bin"
  ⟨(Quic.RangeRemove.RISCV64.imageBytes.map UInt8.ofBitVec).toArray⟩
LEAN
"$lean_bin/lean" --trust=0 Image.lean
cmp riscv64.bin "$trusted/range-remove-images-702a758/riscv64.bin"
printf 'PASS RISC-V Lean image matches frozen linked leaf bytes\n'

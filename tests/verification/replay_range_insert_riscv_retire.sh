#!/usr/bin/env bash
# Validate fetched loads, stores and scalar execution against sealed statements.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(realpath -- "$1")
bin=$(realpath -- "$2")
export PATH="$bin:/usr/bin:/bin"
out=$(mktemp -d "$(realpath -- "$3")/riscv-retire.XXXXXXXX")
printf 'Replay directory %s\n' "$out"

while read -r digest seal; do
  path=$trusted/$seal/source.tar
  printf '%s  %s\n' "$digest" "$path" | sha256sum -c
  tar xf "$path" -C "$out"
done <<'SEALS'
dc77086f1e06d4e02b8528194489b49b04d3e447241e20a003592fea6c03e788 range-insert-rv-x86-decode-expected-ee48952
db2a4e1bc37cbc91ed095f31230c302d208b472e648d6fbc554383af675e6a6e range-insert-rv-fetch-expected-84e527c
29ea320570b075038f2ba0cbc204eee8f577745534a7cfa7400a846edb7a979a range-insert-rv-memory-scalar-expected-b1170ce
SEALS

mkdir -p "$out/oleans/"{Models,Expected,Proofs} "$out/lean/Proofs"
cp "$root/lean/Models/RISCV64WordRAM.lean" "$out/lean/Models/"
cp "$root/lean/Proofs/RISCV64"{LinuxRAM,StableRAM,WordRAM}.lean "$out/lean/Proofs/"
cp "$root/lean/Proofs/QuicRangeInsertRISCV64"{Decode,Fetch,Read,Write,Scalar}.lean "$out/lean/Proofs/"
export LEAN_PATH="$out/oleans:$trusted/put24-riscv64-4d891dd/oleans"
cd "$out/lean"
for module in Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM     Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM     Models/QuicRangeInsertRISCV64     Expected/QuicRangeInsertRISCV64Decode Proofs/QuicRangeInsertRISCV64Decode     Expected/QuicRangeInsertRISCV64Fetch Proofs/QuicRangeInsertRISCV64Fetch     Expected/QuicRangeInsertRISCV64Read Proofs/QuicRangeInsertRISCV64Read     Expected/QuicRangeInsertRISCV64Write Proofs/QuicRangeInsertRISCV64Write     Expected/QuicRangeInsertRISCV64Scalar Proofs/QuicRangeInsertRISCV64Scalar; do
  "$bin/lean" --trust=0 -s 262144 -o "$out/oleans/$module.olean" "$module.lean"
done

while read -r scope theorem statement; do
  proof="Proofs.QuicRangeInsertRISCV64$scope"
  "$bin/lean" --trust=0 --run "$root/tests/runner/lean/CheckScoped.lean"     "$proof" "Expected.QuicRangeInsertRISCV64$scope"     "Quic.RangeInsert.RISCV64.$theorem" "Quic.RangeInsert.RISCV64.$statement" |
    sed -n '/^PASS /p'
  "$bin/leanchecker" --fresh "$proof"
done <<'CLAIMS'
Read read ReadExpected
Write write WriteExpected
Scalar scalar ScalarExpected
CLAIMS
printf 'PASS fresh RISC-V kernel replay\n'

cat > Image.lean <<'LEAN'
import Models.QuicRangeInsertRISCV64
open Quic.RangeInsert.RISCV64
#eval IO.FS.writeBinFile "riscv64.bin" ⟨(imageBytes.map UInt8.ofBitVec).toArray⟩
LEAN
"$bin/lean" --trust=0 Image.lean
cmp riscv64.bin "$trusted/range-insert-images-8fe8dbe/riscv64.bin"
printf 'PASS mapped RISC-V model image matches the sealed linked leaf\n'

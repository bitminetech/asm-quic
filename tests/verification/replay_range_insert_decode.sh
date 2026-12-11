#!/usr/bin/env bash
# Replay the frozen instruction model and compare its bytes to the sealed leaf.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(realpath -- "$1")
bin=$(realpath -- "$2")
export PATH="$bin:/usr/bin:/bin"
target=$3
out=$(mktemp -d "$(realpath -- "$4")/decode-$target.XXXXXXXX")
printf 'Replay directory %s\n' "$out"

seal=$trusted/range-insert-rv-x86-decode-expected-ee48952/source.tar
seal_sha=dc77086f1e06d4e02b8528194489b49b04d3e447241e20a003592fea6c03e788
case "$target" in
  arm64)
    model=ARM64; stage=ARM64; ns=ARM64
    seal=$trusted/range-insert-arm64-decode-expected-3d43f02/source.tar
    seal_sha=0538368181f8c685cb7603aeb4bab180879aec97a9128e308d6054ac4aa83d7f
    cache=$trusted/put24-arm64-f237434/oleans
    image='((words.flatMap Arm64.Program.wordToBytesLE).map UInt8.ofBitVec)'
    theorems=('decode_image DecodeExpected' 'fetch_instruction FetchExpected')
    ;;
  riscv64)
    model=RISCV64; stage=RISCV64; ns=RISCV64
    cache=$trusted/put24-riscv64-4d891dd/oleans
    image='(imageBytes.map UInt8.ofBitVec)'
    theorems=('image_partition ImagePartitionExpected' 'decode_image DecodeExpected' 'fetch_extent FetchExtentExpected')
    ;;
  x86_64)
    model=X86_64; stage=X86; ns=X86_64
    cache=$trusted/put24-x86-3a1ce9d/oleans
    image=image
    theorems=('decode_image DecodeExpected' 'image_partition PartitionExpected' 'fetch_instruction FetchExpected')
    ;;
  *)
    printf 'Unsupported ISA %s\n' "$target" >&2
    exit 2
    ;;
esac

printf '%s  %s\n' "$seal_sha" "$seal" | sha256sum -c
tar xf "$seal" -C "$out"
mkdir -p "$out/oleans/"{Models,Expected,Proofs} "$out/lean/Proofs"
if [[ "$target" == riscv64 ]]; then
  for provider in "$cache"/Models/RISCV64*.olean; do
    ln -s "$provider" "$out/oleans/Models/"
  done
fi
cp "$root/lean/Proofs/QuicRangeInsert${stage}Decode.lean" "$out/lean/Proofs/"
export LEAN_PATH="$out/oleans:$cache"
cd "$out/lean"
for module in "Models/QuicRangeInsert$model" "Expected/QuicRangeInsert${stage}Decode" "Proofs/QuicRangeInsert${stage}Decode"; do
  "$bin/lean" --trust=0 -s 262144 -o "$out/oleans/$module.olean" "$module.lean"
done
proof=Proofs.QuicRangeInsert${stage}Decode
expected=Expected.QuicRangeInsert${stage}Decode
for names in "${theorems[@]}"; do
  read -r theorem statement <<< "$names"
  "$bin/lean" --trust=0 --run "$root/tests/runner/lean/CheckScoped.lean" \
    "$proof" "$expected" "Quic.RangeInsert.$ns.$theorem" "Quic.RangeInsert.$ns.$statement" |
    sed -n '/^PASS /p'
done
"$bin/leanchecker" --fresh "$proof"
cat > Image.lean <<LEAN
import Models.QuicRangeInsert$model
open Quic.RangeInsert.$ns
#eval IO.FS.writeBinFile "$target.bin" ⟨($image).toArray⟩
LEAN
"$bin/lean" --trust=0 Image.lean
cmp "$target.bin" "$trusted/range-insert-images-8fe8dbe/$target.bin"
printf 'PASS %s model image matches the sealed linked leaf\n' "$target"

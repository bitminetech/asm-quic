#!/usr/bin/env bash
# Replay one additional fetched range-insertion obligation from independent sources.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(realpath -- "$1")
bin=$(realpath -- "$2")
export PATH="$bin:/usr/bin:/bin"
target=$3
out=$(mktemp -d "$(realpath -- "$4")/extended-$target.XXXXXXXX")
printf 'Replay directory %s\n' "$out"
mkdir -p "$out/oleans/"{Models,Expected,Proofs}

case "$target" in
  arm64)
    cache=$trusted/put24-arm64-f237434/oleans
    decode=ARM64
    model=ARM64
    name=ARM64Iteration
    ns=ARM64
    theorem=iteration
    expected=IterationExpected
    modules=()
    seals=(range-insert-arm64-decode-expected-3d43f02 range-insert-arm64-iteration-expected-fa25ff9
      range-insert-arm64-exit-expected-f2d2ceb range-insert-arm64-entry-expected-9095547)
    hashes=(0538368181f8c685cb7603aeb4bab180879aec97a9128e308d6054ac4aa83d7f
      ef119ff17da55c2167900c646cd4044ecdbd6ff247f6b9aeb3142e8b2b0d1852
      b10a265ba96183acf19787537d439bf716b38ebae1455c83ff12f60b07f9b4c8
      8e8c0ed78965c328c6b5a1245de36a8836acdf098e469892b4c0e4daa571f195)
    ;;
  riscv64)
    cache=$trusted/put24-riscv64-4d891dd/oleans
    decode=RISCV64
    model=RISCV64
    name=RISCV64Fetch
    ns=RISCV64
    theorem=fetch_decode
    expected=FetchDecodeExpected
    modules=(Models/RISCV64LinuxRAM Models/RISCV64StableRAM Proofs/RISCV64LinuxRAM)
    seals=(range-insert-rv-x86-decode-expected-ee48952 range-insert-rv-fetch-expected-84e527c)
    hashes=(dc77086f1e06d4e02b8528194489b49b04d3e447241e20a003592fea6c03e788
      db2a4e1bc37cbc91ed095f31230c302d208b472e648d6fbc554383af675e6a6e)
    ;;
  *)
    printf 'Unsupported ISA %s\n' "$target" >&2
    exit 2
    ;;
esac

for i in "${!seals[@]}"; do
  path=$trusted/${seals[i]}/source.tar
  printf '%s  %s\n' "${hashes[i]}" "$path" | sha256sum -c
  tar xf "$path" -C "$out"
done
mkdir -p "$out/lean/Proofs"
cp "$root/lean/Proofs/QuicRangeInsert${decode}Decode.lean" "$root/lean/Proofs/QuicRangeInsert$name.lean" "$out/lean/Proofs/"
if [[ "$target" == riscv64 ]]; then
  cp "$root/lean/Proofs/RISCV64LinuxRAM.lean" "$out/lean/Proofs/"
  ln -s "$cache/Models/RISCV64WordRAM.olean" "$out/oleans/Models/"
fi
export LEAN_PATH="$out/oleans:$cache"
cd "$out/lean"
modules+=("Models/QuicRangeInsert$model" "Expected/QuicRangeInsert${decode}Decode"
  "Proofs/QuicRangeInsert${decode}Decode" "Expected/QuicRangeInsert$name" "Proofs/QuicRangeInsert$name")
if [[ "$target" == arm64 ]]; then
  cp "$root/lean/Proofs/QuicRangeInsertARM64"{Entry,Exit}.lean "$out/lean/Proofs/"
  modules+=(Expected/QuicRangeInsertARM64Exit Proofs/QuicRangeInsertARM64Exit
    Expected/QuicRangeInsertARM64Entry Proofs/QuicRangeInsertARM64Entry)
fi
for module in "${modules[@]}"; do
  "$bin/lean" --trust=0 -s 262144 -o "$out/oleans/$module.olean" "$module.lean"
done
proof=Proofs.QuicRangeInsert$name
"$bin/lean" --trust=0 --run "$root/tests/runner/lean/CheckScoped.lean" \
  "$proof" "Expected.QuicRangeInsert$name" "Quic.RangeInsert.$ns.$theorem" "Quic.RangeInsert.$ns.$expected" |
  sed -n '/^PASS /p'
if [[ "$target" == arm64 ]]; then
  proof=Proofs.QuicRangeInsertARM64Exit
  "$bin/lean" --trust=0 --run "$root/tests/runner/lean/CheckScoped.lean" \
    "$proof" Expected.QuicRangeInsertARM64Exit Quic.RangeInsert.ARM64.exit Quic.RangeInsert.ARM64.ExitExpected |
    sed -n '/^PASS /p'
  "$bin/leanchecker" --fresh "$proof"
  proof=Proofs.QuicRangeInsertARM64Entry
  "$bin/lean" --trust=0 --run "$root/tests/runner/lean/CheckScoped.lean" \
    "$proof" Expected.QuicRangeInsertARM64Entry Quic.RangeInsert.ARM64.entry Quic.RangeInsert.ARM64.EntryExpected |
    sed -n '/^PASS /p'
fi
"$bin/leanchecker" --fresh "$proof"
printf 'PASS %s fresh kernel replay\n' "$target"

#!/usr/bin/env bash
# Rebuild a sealed plural range-removal statement and audit all profiles for one ISA.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=$1
trusted=$(cd -- "$2" && pwd)
lean_bin=$(cd -- "$3" && pwd)
export PATH="$lean_bin:/usr/bin:/bin"
work=$(mktemp -d "${TMPDIR:-/tmp}/ranges-remove-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$work"
mkdir -p "$work"/oleans/{Expected,Models,Proofs,Reference}

case "$isa" in
  x86_64)
    suffix=X86
    namespace=X86_64
    archive=ranges-remove-x86-eee8965
    digest=74b809df82289df2672c818d231bc0a2fcd2be603dc25a7fb36aa10bca164468
    cache=put24-x86-3a1ce9d
    profiles=(linux:Linux windows:Windows macos:Macos)
    image='Quic.RangesRemove.X86_64.image'
    modules=(
      Proofs/Baseline Expected/QuicPut24Contract Reference/QuicRangesRemove Expected/QuicRangesRemoveContract Models/QuicRangesRemoveX86_64
      Expected/QuicRangesRemoveBaseline Expected/QuicRangesRemoveX86Iteration Expected/QuicRangesRemoveX86Exit Expected/QuicRangesRemoveX86Entry
      Expected/QuicRangesRemoveX86Call Expected/QuicRangesRemoveX86Trace Expected/QuicRangesRemoveX86Bytes Expected/QuicRangesRemoveX86Baseline
      Proofs/QuicPut24Contract Proofs/QuicRangesRemoveReference Proofs/QuicRangesRemoveBaseline Proofs/QuicRangesRemoveX86Iteration
      Proofs/QuicRangesRemoveX86Exit Proofs/QuicRangesRemoveX86Entry Proofs/QuicRangesRemoveX86Call Proofs/QuicRangesRemoveX86Bytes Proofs/QuicRangesRemoveX86Baseline
    )
    ;;
  arm64)
    suffix=ARM64
    namespace=ARM64
    archive=ranges-remove-arm-eee8965
    digest=a5a4b156b7b6f48ab539c1966c658817808a926f0a53d367c3a95cd3a5843396
    cache=put24-arm64-f237434
    profiles=(linux:Linux windows:Windows macos:Macos)
    image='(Quic.RangesRemove.ARM64.registered .linux).image'
    modules=(
      Proofs/Baseline Expected/QuicPut24Contract Reference/QuicRangesRemove Expected/QuicRangesRemoveContract Models/QuicRangesRemoveARM64
      Expected/QuicRangesRemoveBaseline Expected/QuicRangesRemoveARM64Entry Expected/QuicRangesRemoveARM64Exit Expected/QuicRangesRemoveARM64Iteration
      Expected/QuicRangesRemoveARM64Call Expected/QuicRangesRemoveARM64Trace Expected/QuicRangesRemoveARM64Bytes Expected/QuicRangesRemoveARM64Baseline
      Proofs/QuicPut24Contract Proofs/QuicRangesRemoveReference Proofs/QuicRangesRemoveBaseline Proofs/QuicRangesRemoveARM64Fetch Proofs/QuicRangesRemoveARM64Iteration
      Proofs/QuicRangesRemoveARM64Exit Proofs/QuicRangesRemoveARM64Entry Proofs/QuicRangesRemoveARM64Call Proofs/QuicRangesRemoveARM64Bytes Proofs/QuicRangesRemoveARM64Baseline
    )
    ;;
  riscv64)
    suffix=RISCV64
    namespace=RISCV64
    archive=ranges-remove-rv-c49719c
    digest=83d805a4b582202bf769513370a48646ce20cc07be54b5b26701e13c3899e3ad
    cache=put24-riscv64-4d891dd
    profiles=(linux:Linux)
    image='Quic.RangesRemove.RISCV64.registered.image'
    modules=(
      Proofs/Baseline Expected/QuicPut24Contract Reference/QuicRangesRemove Expected/QuicRangesRemoveContract
      Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM Models/QuicRangesRemoveRISCV64
      Expected/QuicRangesRemoveBaseline Expected/QuicRangesRemoveRISCV64Decode Expected/QuicRangesRemoveRISCV64Fetch
      Expected/QuicRangesRemoveRISCV64Read Expected/QuicRangesRemoveRISCV64Write Expected/QuicRangesRemoveRISCV64Scalar
      Expected/QuicRangesRemoveRISCV64Iteration Expected/QuicRangesRemoveRISCV64Call Expected/QuicRangesRemoveRISCV64Trace
      Expected/QuicRangesRemoveRISCV64Bytes Expected/QuicRangesRemoveRISCV64Baseline
      Proofs/QuicPut24Contract Proofs/QuicRangesRemoveReference Proofs/QuicRangesRemoveBaseline
      Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM
      Proofs/QuicRangesRemoveRISCV64Decode Proofs/QuicRangesRemoveRISCV64Fetch Proofs/QuicRangesRemoveRISCV64Read
      Proofs/QuicRangesRemoveRISCV64Write Proofs/QuicRangesRemoveRISCV64Scalar Proofs/QuicRangesRemoveRISCV64Iteration
      Proofs/QuicRangesRemoveRISCV64Call Proofs/QuicRangesRemoveRISCV64Bytes Proofs/QuicRangesRemoveRISCV64Baseline
    )
    ;;
  *)
    printf 'Usage: %s {arm64|x86_64|riscv64} TRUSTED_ROOT LEAN_BIN\n' "$0" >&2
    exit 2
    ;;
esac

sealed="$trusted/$archive/source.tar"
printf '%s  %s\n' "$digest" "$sealed" | sha256sum -c
tar -xf "$sealed" -C "$work"
export LEAN_PATH="$work/oleans:$trusted/$cache/oleans"
cd "$work/lean"

for module in "${modules[@]}"; do
  if [[ "$module" == Proofs/* && "$module" != Proofs/Baseline ]]; then
    cp "$repo/lean/$module.lean" "$module.lean"
  fi
  "$lean_bin/lean" --trust=0 -s 262144 -o "$work/oleans/$module.olean" "$module.lean"
done

provider="Proofs.QuicRangesRemove${suffix}Baseline"
expected="Expected.QuicRangesRemove${suffix}Baseline"
for profile in "${profiles[@]}"; do
  "$lean_bin/lean" --trust=0 --run "$repo/tests/runner/lean/CheckScoped.lean" \
    "$provider" "$expected" "Quic.RangesRemove.$namespace.${profile%:*}_equal" \
    "Quic.RangesRemove.$namespace.${profile#*:}Expected"
done
"$lean_bin/leanchecker" --fresh "$provider"

cat > Image.lean <<LEAN
import $expected
#eval IO.FS.writeBinFile "leaf.bin" ⟨$image.toArray⟩
LEAN
"$lean_bin/lean" --trust=0 Image.lean
for profile in "${profiles[@]}"; do
  cmp leaf.bin "$trusted/quic-ranges-remove-images-8b35825/${profile%:*}-$isa.bin"
  printf 'PASS exact linked %s %s image\n' "${profile%:*}" "$isa"
done

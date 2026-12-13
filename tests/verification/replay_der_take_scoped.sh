#!/usr/bin/env bash
# Rebuild an independently sealed expected closure, then check the candidate.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=${1:?usage: replay_der_take_scoped.sh ISA EVIDENCE_ROOT LEAN_BIN}
evidence=$(cd -- "${2:?missing evidence root}" && pwd)
lean_bin=$(cd -- "${3:?missing Lean bin directory}" && pwd)
trusted="$evidence/trusted"

case "$isa" in
  arm64)
    suffix=ARM64
    archive=der-take-aligned-arm64-a4ffe7c
    digest=a77f33a873b02807505021269a8cee080ba7a9e9848aa93c512c0da682e7cc0e
    isa_oleans="$trusted/put24-arm64-f237434/oleans"
    isa_modules=(Arm64)
    proof_os=(linux windows macos)
    parts=(Steps Walk Arithmetic)
    ;;
  x86_64)
    suffix=X86_64
    archive=der-take-aligned-x86_64-a4ffe7c
    digest=c7f32ca86ac4ab4ec969c5b5f0da30a297ece3b5cb9a588acb739d24dad804df
    isa_oleans="$trusted/put24-x86-3a1ce9d/oleans"
    isa_modules=(X86)
    proof_os=(linux windows macos)
    parts=(Fetch Steps Walk Arithmetic)
    ;;
  riscv64)
    suffix=RISCV64
    archive=der-take-aligned-riscv64-a4ffe7c
    digest=9f243588c45b4d9619a5068d5bf21f0481a7e4b72597d1009e84d37f57bbdace
    isa_oleans="$trusted/put24-riscv64-4d891dd/oleans"
    isa_modules=(LeanRV64D Sail Sail.olean)
    proof_os=(linux)
    parts=(Decode Steps Walk)
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

out=$(mktemp -d "${TMPDIR:-/tmp}/der-take-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"
cd "$out"
printf '%s  %s\n' 6fd3c53ff5f40bd76d76c965aa50955e5329d1685b484662c155c7af14b15efb \
  "$trusted/der-take-reference-8fa7505/source.tar" | sha256sum -c
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version
printf '%s  %s\n' "$digest" "$trusted/$archive/source.tar" | sha256sum -c
tar -xf "$trusted/$archive/source.tar"
for source in lean/Expected/QuicDerTakeReference.lean lean/Reference/QuicDer{Next,Take}.lean \
  lean/Requirements/QuicDer{Next,Take}.lean \
  lean/Imports/ethlib/EthLib/{Base/ByteOrder,Serialization/Der,Serialization/DerHeader}.lean; do
  tar -xOf "$trusted/der-take-reference-8fa7505/source.tar" "$source" | cmp - "$source"
done
printf 'PASS frozen reference source closure\n'
mkdir oleans
for module in "${isa_modules[@]}"; do cp -a "$isa_oleans/$module" oleans/; done

build() {
  local module=$1 source=${2:-lean/$1.lean}
  mkdir -p "oleans/${module%/*}"
  local memory=6000
  if [[ $module == Proofs/QuicDerTakeX86_64 ]]; then memory=11000; fi
  printf 'BUILD %s\n' "$module"
  timeout 1200 lean -j1 -M "$memory" -s 131072 -o "oleans/$module.olean" "$source"
}
build_candidate() {
  local module=$1
  local source="lean/$module.lean"
  test ! -e "$source"
  cp "$repo/$source" "$source"
  build "$module"
}

for module in EthLib/Base/ByteOrder EthLib/Serialization/Der EthLib/Serialization/DerHeader; do
  build "$module" "lean/Imports/ethlib/$module.lean"
done
for module in Proofs/Baseline Reference/QuicDerNext Requirements/QuicDerNext Reference/QuicDerTake Requirements/QuicDerTake \
  Expected/QuicPut24Contract Expected/QuicDerTakeReference Expected/QuicDerTakeBaseline Expected/QuicDerTakeAligned; do
  build "$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do build "Models/$module"; done
fi
build "Models/QuicDerTake$suffix"
build "Expected/QuicDerTake${suffix}Baseline"
build "Expected/QuicDerTake${suffix}Aligned"
next_reference="$trusted/der-next-reference-bbc4ced/source.tar"
printf '%s  %s\n' 225a9adb91cf5c6fb46b8f7ee94bbfa9bef96548741105ddf289967aff7a2a57 "$next_reference" | sha256sum -c
tar -xf "$next_reference" lean/Expected/QuicDerNextReference.lean
build Expected/QuicDerNextReference
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in QuicDerNextReference QuicDerTakeReference QuicDerTakeBaseline QuicDerTakeAligned; do
  build_candidate "Proofs/$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do build_candidate "Proofs/$module"; done
fi
for part in "${parts[@]}"; do
  build_candidate "Proofs/QuicDerTake$suffix$part"
done
build_candidate "Proofs/QuicDerTake$suffix"
build_candidate "Proofs/QuicDerTake${suffix}Aligned"
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

cp "$repo/tests/runner/lean/CheckScoped.lean" .
lean --run CheckScoped.lean Proofs.QuicDerTakeReference Expected.QuicDerTakeReference \
  Quic.DerTake.reference_correct Quic.DerTake.ReferenceExpected | sed -n '/^PASS/p'
for os in "${proof_os[@]}"; do
  lean --run CheckScoped.lean "Proofs.QuicDerTake${suffix}Aligned" "Expected.QuicDerTake${suffix}Aligned" \
    "Quic.DerTake.$suffix.${os}_aligned_equal" "Quic.DerTake.$suffix.${os^}AlignedExpected" | sed -n '/^PASS/p'
done
timeout 1200 leanchecker --fresh "Proofs.QuicDerTake${suffix}Aligned" > kernel.log
printf 'PASS kernel replay %s\n' "$isa"

if [[ $isa == riscv64 ]]; then
  model=alignedModel
else
  model="(alignedModel .linux)"
fi
cat > Image.lean <<LEAN
import Expected.QuicDerTake${suffix}Aligned

open Quic.DerTake.$suffix

def main (args : List String) : IO Unit := do
  IO.FS.writeBinFile args.head! ⟨$model.image.toArray⟩
LEAN
lean --run Image.lean image.bin
images="$trusted/quic-der-take-images-a1b8ce4"
for os in "${proof_os[@]}"; do
  cmp image.bin "$images/$os-$isa.bin"
  printf 'PASS linked image %s-%s\n' "$os" "$isa"
done
test "$(git -C "$trusted/ethlib-c8ebfed" rev-parse HEAD)" = c8ebfeda63e6603abb6e4db4531f2888bc6b49ec
python3 - "$trusted/ethlib-c8ebfed/EthLib/Serialization/Der.lean" <<'PYTHON'
from pathlib import Path
import sys

def declaration(path):
    source = Path(path).read_bytes()
    start = source.index(b"/-- The tag of one value, and where it lies in its input.")
    end = source.index(b"    return \xe2\x9f\xa8tag, pos, pos + header, pos + header + length\xe2\x9f\xa9", start)
    return source[start:source.index(b"\n", end)]

pinned = declaration(sys.argv[1])
extract = declaration("lean/Imports/ethlib/EthLib/Serialization/DerHeader.lean")
if pinned != extract:
    raise SystemExit("ETHLIB Header and headerAt extraction differs from source")
print("PASS exact ETHLIB Header and headerAt extraction")
PYTHON

sha256sum image.bin expected-oleans.sha256

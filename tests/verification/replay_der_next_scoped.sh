#!/usr/bin/env bash
# Rebuild an independently sealed expected closure, then check the candidate.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=${1:?usage: replay_der_next_scoped.sh ISA EVIDENCE_ROOT LEAN_BIN}
evidence=$(cd -- "${2:?missing evidence root}" && pwd)
lean_bin=$(cd -- "${3:?missing Lean bin directory}" && pwd)
trusted="$evidence/trusted"

case "$isa" in
  arm64)
    suffix=ARM64
    archive=der-next-aligned-arm64-ba53bbb
    digest=1fc4f80e15875554f1e733728c195f9ff532475f79ca96f56c49cce39ef8d84f
    isa_oleans="$trusted/put24-arm64-f237434/oleans"
    isa_modules=(Arm64)
    proof_os=(linux windows macos)
    parts=(Steps Walk Arithmetic)
    ;;
  x86_64)
    suffix=X86_64
    archive=der-next-aligned-x86_64-ba53bbb
    digest=d88945beb65c683b7b935f3b7f4b40c214078bbad2936f3a476506a92361fb97
    isa_oleans="$trusted/put24-x86-3a1ce9d/oleans"
    isa_modules=(X86)
    proof_os=(linux windows macos)
    parts=(Fetch Steps Walk Arithmetic)
    ;;
  riscv64)
    suffix=RISCV64
    archive=der-next-aligned-riscv64-987e2a8
    digest=6af35c0c3a841228962b554f651d98fb7e7498bbac6d6c715c1594646614e754
    isa_oleans="$trusted/put24-riscv64-4d891dd/oleans"
    isa_modules=(LeanRV64D Sail Sail.olean)
    proof_os=(linux)
    parts=(Decode Steps Walk)
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

out=$(mktemp -d "${TMPDIR:-/tmp}/der-next-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"
cd "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version
printf '%s  %s\n' "$digest" "$trusted/$archive/source.tar" | sha256sum -c
tar -xf "$trusted/$archive/source.tar"
reference="$trusted/der-next-reference-bbc4ced/source.tar"
printf '%s  %s\n' 225a9adb91cf5c6fb46b8f7ee94bbfa9bef96548741105ddf289967aff7a2a57 "$reference" | sha256sum -c
for source in lean/{Expected/QuicDerNextReference,Reference/QuicDerNext,Requirements/QuicDerNext}.lean \
  lean/Imports/ethlib/EthLib/{Base/ByteOrder,Serialization/Der,Serialization/DerHeader}.lean; do
  tar -xOf "$reference" "$source" | cmp - "$source"
done
printf 'PASS frozen reference source closure\n'
mkdir oleans
for module in "${isa_modules[@]}"; do cp -a "$isa_oleans/$module" oleans/; done

build() {
  local module=$1 source=${2:-lean/$1.lean}
  mkdir -p "oleans/${module%/*}"
  timeout 240 lean -M 6000 -s 131072 -o "oleans/$module.olean" "$source"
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
for module in Proofs/Baseline Reference/QuicDerNext Requirements/QuicDerNext \
  Expected/QuicPut24Contract Expected/QuicDerNextReference Expected/QuicDerNextBaseline \
  Expected/QuicDerNextAligned; do
  build "$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do build "Models/$module"; done
fi
build "Models/QuicDerNext$suffix"
build "Expected/QuicDerNext${suffix}Baseline"
build "Expected/QuicDerNext${suffix}Aligned"
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in QuicDerNextReference QuicDerNextBaseline QuicDerNextAligned; do
  build_candidate "Proofs/$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do build_candidate "Proofs/$module"; done
fi
for part in "${parts[@]}"; do
  build_candidate "Proofs/QuicDerNext$suffix$part"
done
build_candidate "Proofs/QuicDerNext$suffix"
build_candidate "Proofs/QuicDerNext${suffix}Aligned"
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

cp "$repo/tests/runner/lean/CheckScoped.lean" .
lean --run CheckScoped.lean Proofs.QuicDerNextReference Expected.QuicDerNextReference \
  Quic.DerNext.reference_correct Quic.DerNext.ReferenceExpected | sed -n '/^PASS/p'
for os in "${proof_os[@]}"; do
  lean -M 6000 --run CheckScoped.lean "Proofs.QuicDerNext${suffix}Aligned" "Expected.QuicDerNext${suffix}Aligned" \
    "Quic.DerNext.$suffix.${os}_aligned_equal" "Quic.DerNext.$suffix.${os^}AlignedExpected" | sed -n '/^PASS/p'
done
timeout 240 leanchecker --fresh "Proofs.QuicDerNext${suffix}Aligned"
printf 'PASS kernel replay %s\n' "$isa"

prefix="Quic.DerNext.$suffix.prefixImage"
if [[ $isa == riscv64 ]]; then
  prefix='(Quic.DerNext.RISCV64.prefixBytes.map UInt8.ofBitVec)'
fi
cat > Image.lean <<LEAN
import Expected.QuicDerNext${suffix}Aligned

def main (args : List String) : IO Unit := do
  IO.FS.writeBinFile args.head! ⟨($prefix ++ Quic.DerNext.$suffix.image).toArray⟩
LEAN
lean --run Image.lean image.bin
images="$trusted/quic-der-next-images-df7a7b7"
for os in "${proof_os[@]}"; do
  cmp image.bin "$images/$os-$isa.bin"
  printf 'PASS linked image %s-%s\n' "$os" "$isa"
done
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

cp "$repo/tests/runner/lean/QuicDerNextVectors.lean" .
lean --run QuicDerNextVectors.lean
sha256sum image.bin expected-oleans.sha256

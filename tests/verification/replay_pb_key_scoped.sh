#!/usr/bin/env bash
# Rebuild an independently sealed expected closure, then check the candidate.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=${1:?usage: replay_pb_key_scoped.sh ISA EVIDENCE_ROOT LEAN_BIN}
archive=pb-key-expected-f0ab21f
digest=e8c23ff09d40aa7646640aa6391713ca74dd56ffa3081cb59bb3525de09b076e
evidence=$(cd -- "${2:?missing evidence root}" && pwd)
lean_bin=$(cd -- "${3:?missing Lean bin directory}" && pwd)
trusted="$evidence/trusted"

case "$isa" in
  arm64)
    suffix=ARM64
    isa_oleans="$trusted/put24-arm64-f237434/oleans"
    isa_modules=(Arm64)
    proof_os=(linux windows macos)
    parts=(Steps Arithmetic Walk)
    ;;
  x86_64)
    suffix=X86_64
    isa_oleans="$trusted/put24-x86-3a1ce9d/oleans"
    isa_modules=(X86)
    proof_os=(linux windows macos)
    parts=(Fetch Steps Arithmetic Walk)
    ;;
  riscv64)
    suffix=RISCV64
    isa_oleans="$trusted/put24-riscv64-4d891dd/oleans"
    isa_modules=(LeanRV64D Sail Sail.olean)
    proof_os=(linux)
    parts=(Decode Steps Walk)
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

out=$(mktemp -d "${TMPDIR:-/tmp}/pb-key-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"
cd "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version
for archived in \
  "$digest $archive" \
  "3fd7fd58e29be2ff354d5255a870d10c75df9329d6cfb914164ff541795d2286 pb-key-reference-33d525e" \
  "6dce46a473bb85f19bec6ae4e514434861e40c00d7bedffd7ed0851226288233 pb-key-ethlib-c8ebfed"; do
  read -r checksum directory <<< "$archived"
  printf '%s  %s\n' "$checksum" "$trusted/$directory/source.tar" | sha256sum -c
done
tar -xf "$trusted/$archive/source.tar"
tar -xf "$trusted/pb-key-ethlib-c8ebfed/source.tar"
source=lean/Reference/QuicPbKey.lean
tar -xOf "$trusted/pb-key-reference-33d525e/source.tar" "$source" | cmp - "$source"
cmp "$repo/$source" "$source"
mkdir oleans
for module in "${isa_modules[@]}"; do cp -a "$isa_oleans/$module" oleans/; done

build() {
  local module=$1 source=${2:-lean/$1.lean}
  mkdir -p "oleans/${module%/*}"
  timeout 180 lean -j2 -M 6000 -s 65536 -o "oleans/$module.olean" "$source"
}
build_candidate() {
  local module=$1
  local source="lean/$module.lean"
  test ! -e "$source"
  cp "$repo/$source" "$source"
  build "$module"
}

for module in EthLib/Base/ByteOrder EthLib/Base/Bytes EthLib/Networking/Encoding/{Varint,ByteReader,Protobuf}; do
  build "$module" "$module.lean"
done
for module in Proofs/Baseline Reference/QuicPbKey Requirements/QuicPbKey \
  Expected/QuicPut24Contract Expected/QuicPbKeyReference Expected/QuicPbKeyBaseline; do
  build "$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do build "Models/$module"; done
fi
build "Models/QuicPbKey$suffix"
build "Expected/QuicPbKey${suffix}Baseline"
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in QuicPbKeyReference QuicPbKeyBaseline; do
  build_candidate "Proofs/$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do build_candidate "Proofs/$module"; done
fi
for part in "${parts[@]}"; do
  build_candidate "Proofs/QuicPbKey$suffix$part"
done
build_candidate "Proofs/QuicPbKey$suffix"
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

cp "$repo/tests/runner/lean/CheckScoped.lean" .
lean --run CheckScoped.lean Proofs.QuicPbKeyReference Expected.QuicPbKeyReference \
  Quic.PbKey.reference_correct Quic.PbKey.ReferenceExpected | sed -n '/^PASS/p'
for os in "${proof_os[@]}"; do
  lean --run CheckScoped.lean "Proofs.QuicPbKey$suffix" "Expected.QuicPbKey${suffix}Baseline" \
    "Quic.PbKey.$suffix.${os}_equal" "Quic.PbKey.$suffix.${os^}Expected" | sed -n '/^PASS/p'
done
timeout 300 leanchecker --fresh "Proofs.QuicPbKey$suffix" > kernel.log
printf 'PASS kernel replay %s\n' "$isa"

cat > Image.lean <<LEAN
import Models.QuicPbKey$suffix

def main (args : List String) : IO Unit := do
  IO.FS.writeBinFile args.head! ⟨Quic.PbKey.$suffix.image.toArray⟩
LEAN
lean --run Image.lean image.bin
images="$trusted/quic-pb-key-images-fe988e3"
if [[ $isa == riscv64 ]]; then
  cmp image.bin "$images/linux-riscv64-fetch.bin"
  head -c 70 image.bin | cmp - "$images/linux-riscv64.bin"
  printf '\023\000' | cmp - <(tail -c 2 image.bin)
  printf 'PASS linked image linux-riscv64 and fetch padding\n'
else
  for os in "${proof_os[@]}"; do
    cmp image.bin "$images/$os-$isa.bin"
    printf 'PASS linked image %s-%s\n' "$os" "$isa"
  done
fi
test "$(git -C "$trusted/ethlib-c8ebfed" rev-parse HEAD)" = c8ebfeda63e6603abb6e4db4531f2888bc6b49ec
if [[ $isa == x86_64 ]]; then
  cp "$repo/tests/runner/lean/QuicPbKeyVectors.lean" .
  timeout 180 lean --run QuicPbKeyVectors.lean
fi
sha256sum image.bin expected-oleans.sha256 kernel.log

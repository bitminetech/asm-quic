#!/usr/bin/env bash
# Rebuild an independently sealed expected closure, then check the candidate.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=${1:?usage: replay_alpn_libp2p_scoped.sh ISA EVIDENCE_ROOT LEAN_BIN}
archive="alpn-libp2p-aligned-$isa-edf40e4"
evidence=$(cd -- "${2:?missing evidence root}" && pwd)
lean_bin=$(cd -- "${3:?missing Lean bin directory}" && pwd)
trusted="$evidence/trusted"

case "$isa" in
  arm64)
    digest=fab8a8c1aeb3ffd0de45c68bdde1ff29b7975dc09f9cae0685dea9cb0909fb32
    suffix=ARM64
    isa_oleans="$trusted/put24-arm64-f237434/oleans"
    isa_modules=(Arm64)
    proof_os=(linux windows macos)
    parts=(Steps Walk Result Safety Execution)
    ;;
  x86_64)
    digest=20c8eefa49eedd874abd3d8bb88cca952eb39c0733038cd6306949b3be4b4888
    suffix=X86_64
    isa_oleans="$trusted/put24-x86-3a1ce9d/oleans"
    isa_modules=(X86)
    proof_os=(linux windows macos)
    parts=(Steps Walk Result Safety Execution)
    ;;
  riscv64)
    digest=2553d7ef32eded513f45269d34586be17aa11b6a15e811fc33d00f3dd81085cd
    suffix=RISCV64
    isa_oleans="$trusted/put24-riscv64-4d891dd/oleans"
    isa_modules=(LeanRV64D Sail Sail.olean)
    proof_os=(linux)
    parts=(Decode Safety Steps Setup Header Finish Advance Length Compare Scan)
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

out=$(mktemp -d "${TMPDIR:-/tmp}/alpn-libp2p-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"
cd "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version
for archived in \
  "$digest $archive" \
  "a77a3f7ba5bc5ced4e79c1297d3064db5622e1ffedf490581f94f37ae76efe89 alpn-libp2p-reference-77edc0c" \
  "5ea1425a21e547d0890a922d917569e8412ca367f3f6a35ea8d28f59b8904473 sigalgs-ok-ethlib-c8ebfed"; do
  read -r checksum directory <<< "$archived"
  printf '%s  %s\n' "$checksum" "$trusted/$directory/source.tar" | sha256sum -c
done
tar -xf "$trusted/$archive/source.tar"
ethlib="$trusted/ethlib-c8ebfed"
ethlib_commit=c8ebfeda63e6603abb6e4db4531f2888bc6b49ec
test "$(git -C "$ethlib" rev-parse HEAD)" = "$ethlib_commit"
source=lean/Reference/QuicAlpnLibp2p.lean
tar -xOf "$trusted/alpn-libp2p-reference-77edc0c/source.tar" "$source" | cmp - "$source"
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

for module in EthLib/Base/{List,ByteOrder,Except,Bytes} EthLib/Networking/Encoding/ByteReader \
  EthLib/Networking/Quic/Tls/{Wire,Messages,Extensions}; do
  mkdir -p "${module%/*}"
  tar -xOf "$trusted/sigalgs-ok-ethlib-c8ebfed/source.tar" "$module.lean" > "$module.lean"
  if [[ $module == EthLib/Base/Bytes ]]; then
    # Lean 4.29.1 renamed these proof lemmas. The definitions are unchanged.
    git -C "$ethlib" show "$ethlib_commit:$module.lean" |
      sed -e 's/dite_eq_left h/dif_pos h/' -e 's/dite_eq_right h/dif_neg h/' | cmp - "$module.lean"
  else
    git -C "$ethlib" show "$ethlib_commit:$module.lean" | cmp - "$module.lean"
  fi
  build "$module" "$module.lean"
done
for module in Proofs/Baseline Reference/QuicAlpnLibp2p Requirements/QuicAlpnLibp2p \
  Expected/QuicPut24Contract Expected/QuicAlpnLibp2pReference Expected/QuicAlpnLibp2pBaseline; do
  build "$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do build "Models/$module"; done
fi
build "Models/QuicAlpnLibp2p$suffix"
build "Expected/QuicAlpnLibp2p${suffix}Baseline"
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in QuicAlpnLibp2pReference QuicAlpnLibp2pBaseline; do
  build_candidate "Proofs/$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do build_candidate "Proofs/$module"; done
fi
for part in "${parts[@]}"; do
  build_candidate "Proofs/QuicAlpnLibp2p$suffix$part"
done
build_candidate "Proofs/QuicAlpnLibp2p${suffix}Baseline"
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

cp "$repo/tests/runner/lean/CheckScoped.lean" .
lean --run CheckScoped.lean Proofs.QuicAlpnLibp2pReference Expected.QuicAlpnLibp2pReference \
  Quic.AlpnLibp2p.reference_correct Quic.AlpnLibp2p.ReferenceExpected | sed -n '/^PASS/p'
for os in "${proof_os[@]}"; do
  lean --run CheckScoped.lean "Proofs.QuicAlpnLibp2p${suffix}Baseline" "Expected.QuicAlpnLibp2p${suffix}Baseline" \
    "Quic.AlpnLibp2p.$suffix.${os}_equal" "Quic.AlpnLibp2p.$suffix.${os^}Expected" | sed -n '/^PASS/p'
done
timeout 300 leanchecker --fresh "Proofs.QuicAlpnLibp2p${suffix}Baseline" > kernel.log
printf 'PASS kernel replay %s\n' "$isa"

image="Quic.AlpnLibp2p.$suffix.image"
if [[ $isa == riscv64 ]]; then image='(Quic.AlpnLibp2p.RISCV64.bytes.map UInt8.ofBitVec)'; fi
cat > Image.lean <<LEAN
import Models.QuicAlpnLibp2p$suffix

def main (args : List String) : IO Unit := do
  IO.FS.writeBinFile args.head! ⟨$image.toArray⟩
LEAN
lean --run Image.lean image.bin
images="$trusted/quic-alpn-libp2p-images-9d0dccf"
if [[ $isa == riscv64 ]]; then
  cmp image.bin "$images/linux-riscv64-fetch.bin"
  head -c 150 image.bin | cmp - "$images/linux-riscv64.bin"
  printf '\023\000' | cmp - <(tail -c 2 image.bin)
  printf 'PASS linked image linux-riscv64 and fetch padding\n'
else
  for os in "${proof_os[@]}"; do
    cmp image.bin "$images/$os-$isa.bin"
    printf 'PASS linked image %s-%s\n' "$os" "$isa"
  done
fi
if [[ $isa == x86_64 ]]; then
  cp "$repo/tests/runner/lean/QuicAlpnLibp2pVectors.lean" .
  timeout 180 lean --run QuicAlpnLibp2pVectors.lean
fi
sha256sum image.bin expected-oleans.sha256 kernel.log

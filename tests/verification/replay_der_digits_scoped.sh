#!/usr/bin/env bash
# Rebuild an independently sealed expected closure, then check the candidate.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=${1:?usage: replay_der_digits_scoped.sh ISA EVIDENCE_ROOT LEAN_BIN}
evidence=$(cd -- "${2:?missing evidence root}" && pwd)
lean_bin=$(cd -- "${3:?missing Lean bin directory}" && pwd)
trusted="$evidence/trusted"

case "$isa" in
  arm64)
    suffix=ARM64
    archive=der-digits-arm-equal-1c4dfa2
    digest=b71c982a1e0b3e359e07dc4f23a82a7782a1676f680ae82eb43b1d88eef5d763
    isa_oleans="$trusted/put24-arm64-f237434/oleans"
    isa_modules=(Arm64)
    proof_os=(linux windows macos)
    ;;
  x86_64)
    suffix=X86_64
    archive=der-digits-x86-equal-7e795b1
    digest=9b842c97d4d0e373b11875c393cbbdcd7eb2a30e1142e1562c57653eb95381de
    isa_oleans="$trusted/put24-x86-3a1ce9d/oleans"
    isa_modules=(X86)
    proof_os=(linux windows macos)
    ;;
  riscv64)
    suffix=RISCV64
    archive=der-digits-rv-equal-cc6d869
    digest=4442685cac9dcce04e9a099e39a898f48b8414ffe1ba4ff144957725dc250393
    isa_oleans="$trusted/put24-riscv64-4d891dd/oleans"
    isa_modules=(LeanRV64D Sail Sail.olean)
    proof_os=(linux)
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

out=$(mktemp -d "${TMPDIR:-/tmp}/der-digits-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"
cd "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version
printf '%s  %s\n' "$digest" "$trusted/$archive/source.tar" | sha256sum -c
tar -xf "$trusted/$archive/source.tar"
mkdir oleans
for module in "${isa_modules[@]}"; do cp -a "$isa_oleans/$module" oleans/; done

build() {
  local module=$1 source=${2:-lean/$1.lean}
  mkdir -p "oleans/${module%/*}"
  lean -s 131072 -o "oleans/$module.olean" "$source"
}
build_candidate() {
  local module=$1
  local source="lean/$module.lean"
  test ! -e "$source"
  cp "$repo/$source" "$source"
  build "$module"
}

for module in EthLib/Base/Except EthLib/Serialization/Der EthLib/Networking/Libp2p/Tls; do
  build "$module" "lean/Imports/ethlib/$module.lean"
done
for module in Proofs/Baseline Reference/QuicDerDigits Requirements/QuicDerDigits \
  Expected/QuicPut24Contract Expected/QuicDerDigitsReference Expected/QuicDerDigitsBaseline; do
  build "$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do build "Models/$module"; done
fi
build "Models/QuicDerDigits$suffix"
build "Expected/QuicDerDigits${suffix}Baseline"
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in QuicDerDigitsReference QuicDerDigitsArithmetic QuicDerDigitsBaseline; do
  build_candidate "Proofs/$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM QuicDerDigitsRISCV64Decode \
    QuicDerDigitsRISCV64Steps; do
    build_candidate "Proofs/$module"
  done
fi
build_candidate "Proofs/QuicDerDigits$suffix"
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

cp "$repo/tests/runner/lean/CheckScoped.lean" .
lean --run CheckScoped.lean Proofs.QuicDerDigitsReference Expected.QuicDerDigitsReference \
  Quic.DerDigits.reference_correct Quic.DerDigits.ReferenceExpected | sed -n '/^PASS/p'
for os in "${proof_os[@]}"; do
  lean --run CheckScoped.lean "Proofs.QuicDerDigits$suffix" "Expected.QuicDerDigits${suffix}Baseline" \
    "Quic.DerDigits.$suffix.${os}_equal" "Quic.DerDigits.$suffix.${os^}Expected" | sed -n '/^PASS/p'
done
leanchecker --fresh "Proofs.QuicDerDigits$suffix"
printf 'PASS kernel replay %s\n' "$isa"

cat > Image.lean <<LEAN
import Models.QuicDerDigits$suffix

def main (args : List String) : IO Unit := do
  IO.FS.writeBinFile args.head! ⟨Quic.DerDigits.$suffix.image.toArray⟩
LEAN
if [[ $isa == riscv64 ]]; then
  sed -i '/IO.FS.writeBinFile/a\  IO.FS.writeBinFile args[1]! ⟨(Quic.DerDigits.RISCV64.fetchBytes.map UInt8.ofBitVec).toArray⟩' Image.lean
fi
lean --run Image.lean image.bin fetch.bin
images="$trusted/quic-der-digits-images-9ef7df8"
for os in "${proof_os[@]}"; do
  cmp image.bin "$images/$os-$isa.bin"
  printf 'PASS linked image %s-%s\n' "$os" "$isa"
done
if [[ $isa == riscv64 ]]; then
  cmp fetch.bin "$images/linux-riscv64-fetch.bin"
  printf 'PASS linked RV64 fetch extent\n'
fi

cp "$repo/tests/runner/lean/QuicDerDigitsVectors.lean" .
lean --run QuicDerDigitsVectors.lean
sha256sum image.bin expected-oleans.sha256

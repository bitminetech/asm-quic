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
    archive=der-digits-aligned-arm-3b5e42b
    digest=07ee703da1c1eac2f7ac9a3d125a2c311b47629c9558391105d20df52f1866d2
    isa_oleans="$trusted/put24-arm64-f237434/oleans"
    isa_modules=(Arm64)
    proof_os=(linux windows macos)
    ;;
  x86_64)
    suffix=X86_64
    archive=der-digits-aligned-x86-3b5e42b
    digest=627be88d9388fc507c75a9286c604e7308e042379b0dd3e73e9cf7ec235a0443
    isa_oleans="$trusted/put24-x86-3a1ce9d/oleans"
    isa_modules=(X86)
    proof_os=(linux windows macos)
    ;;
  riscv64)
    suffix=RISCV64
    archive=der-digits-aligned-rv-3b5e42b
    digest=f67c13606035130c9f0c65074db2bcabd23e918bf83f950572e4cd8b65060567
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
reference="$trusted/der-digits-reference-b0d4c18/source.tar"
printf '%s  %s\n' 2dd6b2f907231cc61afc08f7b791b6b95782b4dadf817e53e5ce8138324b96fc "$reference" | sha256sum -c
for source in lean/{Reference,Requirements}/QuicDerDigits.lean lean/Expected/QuicDerDigitsReference.lean \
  lean/Imports/ethlib/EthLib/{Base/Except,Serialization/Der,Networking/Libp2p/Tls}.lean; do
  tar -xOf "$reference" "$source" | cmp - "$source"
done
ethlib="$trusted/ethlib-c8ebfed"
ethlib_commit=c8ebfeda63e6603abb6e4db4531f2888bc6b49ec
test "$(git -C "$ethlib" rev-parse HEAD)" = "$ethlib_commit"
python3 - "$ethlib" "$ethlib_commit" <<'PYTHON'
from pathlib import Path
import re
import subprocess
import sys

snapshot = sys.argv[1]
commit = sys.argv[2]
extract = Path("lean/Imports/ethlib")

def original(name):
    return subprocess.check_output(
        ["git", "-C", snapshot, "show", f"{commit}:{name}"], text=True
    )

def declaration(source, pattern):
    return re.search(pattern, source, re.MULTILINE | re.DOTALL)[0]

except_source = "EthLib/Base/Except.lean"
assert (extract / except_source).read_text() == original(except_source)
for name, pattern in (
    ("EthLib/Serialization/Der.lean", r"^inductive Error where.*?^  deriving Repr, DecidableEq"),
    ("EthLib/Networking/Libp2p/Tls.lean", r"^inductive TlsCertError where.*?^  deriving Repr, DecidableEq"),
    ("EthLib/Networking/Libp2p/Tls.lean", r"^def decimal .*?return n \* 10 \+ \(byte.toNat - 48\)\) 0$"),
):
    assert declaration((extract / name).read_text(), pattern) == declaration(original(name), pattern)
print("PASS ETHLIB error and decimal declarations from the pinned snapshot")
PYTHON
mkdir oleans
for module in "${isa_modules[@]}"; do cp -a "$isa_oleans/$module" oleans/; done

build() {
  local module=$1 source=${2:-lean/$1.lean}
  mkdir -p "oleans/${module%/*}"
  timeout 240 lean --trust=0 -j2 -M 6000 -s 131072 -o "oleans/$module.olean" "$source"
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
timeout 120 lean --trust=0 -j2 -M 6000 --run CheckScoped.lean Proofs.QuicDerDigitsReference Expected.QuicDerDigitsReference \
  Quic.DerDigits.reference_correct Quic.DerDigits.ReferenceExpected | sed -n '/^PASS/p'
for os in "${proof_os[@]}"; do
  timeout 120 lean --trust=0 -j2 -M 6000 --run CheckScoped.lean "Proofs.QuicDerDigits$suffix" "Expected.QuicDerDigits${suffix}Baseline" \
    "Quic.DerDigits.$suffix.${os}_equal" "Quic.DerDigits.$suffix.${os^}Expected" | sed -n '/^PASS/p'
done
timeout 240 leanchecker --fresh "Proofs.QuicDerDigits$suffix"
printf 'PASS kernel replay %s\n' "$isa"

cat > Image.lean <<LEAN
import Models.QuicDerDigits$suffix

def main (args : List String) : IO Unit := do
  IO.FS.writeBinFile args.head! ⟨Quic.DerDigits.$suffix.image.toArray⟩
LEAN
if [[ $isa == riscv64 ]]; then
  sed -i '/IO.FS.writeBinFile/a\  IO.FS.writeBinFile args[1]! ⟨(Quic.DerDigits.RISCV64.fetchBytes.map UInt8.ofBitVec).toArray⟩' Image.lean
fi
timeout 120 lean --trust=0 -j2 -M 6000 --run Image.lean image.bin fetch.bin
images="$trusted/quic-der-digits-images-9f27bd8"
for os in "${proof_os[@]}"; do
  cmp image.bin "$images/$os-$isa.bin"
  printf 'PASS linked image %s-%s\n' "$os" "$isa"
done
if [[ $isa == riscv64 ]]; then
  cmp fetch.bin "$images/linux-riscv64-fetch.bin"
  printf 'PASS linked RV64 fetch extent\n'
fi

cp "$repo/tests/runner/lean/QuicDerDigitsVectors.lean" .
timeout 120 lean --trust=0 -j2 -M 6000 --run QuicDerDigitsVectors.lean
sha256sum image.bin expected-oleans.sha256

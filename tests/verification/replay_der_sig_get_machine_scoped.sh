#!/usr/bin/env bash
# Rebuild an independently sealed expected closure, then check the proved machine components.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=${1:?usage: replay_der_sig_get_machine_scoped.sh ISA EVIDENCE_ROOT LEAN_BIN}
evidence=$(cd -- "${2:?missing evidence root}" && pwd)
lean_bin=$(cd -- "${3:?missing Lean bin directory}" && pwd)
trusted="$evidence/trusted"

platform_models=()
platform_proofs=()

case "$isa" in
  arm64)
    suffix=ARM64
    archive=der-sig-get-expected-23d3f66
    digest=5ce468b93ba80b6f64d0c931dba0d0b52bc0f554c35630f8f547ad5dc3d1ee30
    isa_oleans="$trusted/put24-arm64-f237434/oleans"
    isa_modules=(Arm64)
    candidate=(ARM64Steps ARM64Memory ARM64Prefix ARM64Body ARM64Setup ARM64Return ARM64Trace ARM64Witness ARM64)
    machine=(ARM64Execution ARM64Integer ARM64Call ARM64Borrow ARM64Nested ARM64Steps
      ARM64Memory ARM64Prologue ARM64Sizing ARM64Setup ARM64Header ARM64Sequence ARM64FirstCall ARM64Resume ARM64SecondCall ARM64Return ARM64Results ARM64Reject ARM64ExactFrame ARM64TraceSites
      ARM64Publication ARM64FirstReturn ARM64Obligations ARM64Footprint)
    roots=()
    ;;
  x86_64)
    suffix=X86_64
    archive=der-sig-get-expected-764f6cc
    digest=8018dbf44accf119ac764d274cc9540cb84a388537587b17a3fa762dd138d78e
    isa_oleans="$trusted/put24-x86-3a1ce9d/oleans"
    isa_modules=(X86)
    candidate=(X86_64Fetch X86_64Steps X86_64Memory X86_64Prefix X86_64Blocks X86_64Body
      X86_64Return X86_64Setup X86_64Trace X86_64Witness X86_64)
    machine=(X86_64Execution X86_64Call X86_64Integer X86_64Borrow X86_64Nested
      X86_64Steps X86_64Blocks X86_64Capacity X86_64Sizing X86_64Memory X86_64Header
      X86_64Setup X86_64Return X86_64Results X86_64Second X86_64Formula X86_64Sites X86_64Path
      X86_64Publication X86_64FirstReturn X86_64Obligations X86_64Footprint)
    roots=()
    ;;
  riscv64)
    suffix=RISCV64
    archive=der-sig-get-expected-f788b54
    digest=4687e08fe056bf604fdda135a151266f1acee395c8200a3b9ab7bf586a3c06be
    isa_oleans="$trusted/put24-riscv64-4d891dd/oleans"
    isa_modules=(LeanRV64D Sail Sail.olean)
    platform_models=(Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM)
    platform_proofs=(Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM)
    candidate=(RISCV64Decode RISCV64Scalar RISCV64Access RISCV64Core RISCV64Values
      RISCV64Memory RISCV64Setup RISCV64Loops RISCV64Trace RISCV64Return RISCV64Witness
      RISCV64Output RISCV64Prefix RISCV64)
    machine=(RISCV64Decode RISCV64Call RISCV64Geometry RISCV64State RISCV64Borrow
      RISCV64Resolved RISCV64Nested RISCV64Scalar RISCV64Memory RISCV64Blocks RISCV64Stack
      RISCV64Capacity RISCV64Finish RISCV64Header RISCV64Setup RISCV64Publication RISCV64Formula
      RISCV64Path RISCV64Sites RISCV64Output RISCV64FirstReturn RISCV64Obligations RISCV64Footprint)
    roots=()
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

out=$(mktemp -d "${TMPDIR:-/tmp}/der-sig-get-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"
cd "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version
printf '%s  %s\n' "$digest" "$trusted/$archive/source.tar" | sha256sum -c
tar -xf "$trusted/$archive/source.tar"
ethlib="$trusted/der-int-put-ethlib-c8ebfed/source.tar"
printf '%s  %s\n' 9025e628ee8728bcf727db3d8c57ac66249efbaa133107c7666196f3987cfbbe "$ethlib" | sha256sum -c
tar -xf "$ethlib"
# Rebind only the checked INTEGER reader's registered linked addresses.
callee="$trusted/der-sig-get-callee-f5d6609/source.tar"
leaf_baseline=lean/Expected/QuicDerIntGetBaseline.lean
printf '%s  %s\n' 618f85ef2329e69ed50040065a4b110ae26beb83c05495833ff6bbb541d35dd5 "$callee" | sha256sum -c
mv "$leaf_baseline" integer-original.lean
tar -xf "$callee" "$leaf_baseline"
printf '%s  %s\n' 0f7607078ef5fa6af2f0901673cef7f4253960e6b43dc0c9b94a6c99a051f1c7 "$leaf_baseline" | sha256sum -c
python3 - integer-original.lean "$leaf_baseline" <<'PYTHON'
import re
import sys
from pathlib import Path

def erase_addresses(path):
    text = Path(path).read_text()
    pattern = r"(^def (?:linkedEntry|linkedCalls) : [^\n]+\n(?:  \| [^\n]+\n)+)"
    text, count = re.subn(pattern, lambda m: re.sub(r"0x[0-9a-fA-F]+", "ADDRESS", m[0]), text, flags=re.M)
    if count != 2:
        raise SystemExit("Could not locate both INTEGER registration definitions")
    return text

if erase_addresses(sys.argv[1]) != erase_addresses(sys.argv[2]):
    raise SystemExit("INTEGER overlay changes more than linked address literals")
PYTHON
mkdir oleans
for module in "${isa_modules[@]}"; do cp -a "$isa_oleans/$module" oleans/; done

build() {
  local module=$1 source=${2:-lean/$1.lean}
  mkdir -p "$(dirname "oleans/$module")"
  timeout 240 lean -M 6000 -s 131072 -o "oleans/$module.olean" "$source"
}
build_candidate() {
  local module=$1
  local source="lean/$module.lean"
  test ! -e "$source"
  cp "$repo/$source" "$source"
  build "$module"
}

for module in EthLib/Base/ByteOrder EthLib/Serialization/Der; do
  cmp "$module.lean" "$trusted/ethlib-c8ebfed/$module.lean"
  build "$module" "$module.lean"
done
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicDerIntPut Reference/QuicDerIntGet Requirements/QuicDerIntGet Expected/QuicDerIntGetBaseline; do
  build "$module"
done
for module in "${platform_models[@]}"; do build "$module"; done
build "Models/QuicDerIntGet$suffix"
build "Expected/QuicDerIntGet${suffix}Baseline"
for module in Reference/QuicDerSigGet Expected/QuicDerSigGetLinked Expected/QuicDerSigGetBaseline Expected/QuicDerSigGetReference "Models/QuicDerSigGet$suffix" "Expected/QuicDerSigGet${suffix}Baseline"; do
  cmp "lean/$module.lean" "$repo/lean/$module.lean"
  build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in "${platform_proofs[@]}"; do build_candidate "$module"; done
build_candidate Proofs/QuicDerIntPutReference
for module in Reference Baseline Control "${candidate[@]}"; do
  build_candidate "Proofs/QuicDerIntGet$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

build_candidate Proofs/QuicDerSigGetLinked
build_candidate Proofs/QuicDerSigGetComposition
for module in "${machine[@]}"; do build_candidate "Proofs/QuicDerSigGet$module"; done
sha256sum -c expected-oleans.sha256 >/dev/null
for module in "${roots[@]}"; do
  timeout 600 leanchecker --fresh "Proofs.QuicDerSigGet$module"
done
if (( ${#roots[@]} > 0 )); then
  printf 'PASS kernel replay for the proved %s components\n' "$isa"
fi

if [[ $isa == riscv64 ]]; then
  cp "$repo/tests/runner/lean/CheckScoped.lean" .
  for pair in decode_image:DecodeExpected fetch_decode:FetchDecodeExpected; do
    lean --run CheckScoped.lean Proofs.QuicDerSigGetRISCV64Decode Models.QuicDerSigGetRISCV64 \
      "Quic.DerSigGet.RISCV64.${pair%:*}" "Quic.DerSigGet.RISCV64.${pair#*:}" | sed -n '/^PASS/p'
  done
fi
pairs=(linuxEqual:LinuxExpected)
if [[ $isa != riscv64 ]]; then
  pairs+=(macosEqual:MacosExpected windowsEqual:WindowsExpected)
fi
(
  sealed="QuicDerSigGet${suffix}Sealed"
  cp "$repo/tests/runner/lean/$sealed.lean" "$repo/tests/runner/lean/CheckScoped.lean" .
  build "$sealed" "$sealed.lean"
  timeout 600 leanchecker --fresh "$sealed"
  for pair in "${pairs[@]}"; do
    lean --run CheckScoped.lean "$sealed" "Expected.QuicDerSigGet${suffix}Baseline" \
      "Quic.DerSigGet.$suffix.${pair%:*}" "Quic.DerSigGet.$suffix.${pair#*:}" | sed -n '/^PASS/p'
  done
)
cp "$repo/tests/runner/lean/QuicDerSigGetRegistration.lean" .
lean --run QuicDerSigGetRegistration.lean > registration.tsv
python3 "$repo/tests/verification/check_der_sig_get_linked.py" "$evidence" registration.tsv

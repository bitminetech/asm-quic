#!/usr/bin/env bash
# Rebuild an independently sealed expected closure, then check the candidate.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=${1:?usage: replay_der_int_get_scoped.sh ISA EVIDENCE_ROOT LEAN_BIN}
evidence=$(cd -- "${2:?missing evidence root}" && pwd)
lean_bin=$(cd -- "${3:?missing Lean bin directory}" && pwd)
trusted="$evidence/trusted"

platform_models=()
platform_proofs=()

case "$isa" in
  arm64)
    suffix=ARM64
    archive=der-int-get-expected-2844573
    digest=eed24937290395ee48fa18c8c65dbc480b111d3844b25fa2f342d4c12a205e16
    isa_oleans="$trusted/put24-arm64-f237434/oleans"
    isa_modules=(Arm64)
    proof_os=(linux windows macos)
    candidate=(ARM64Steps ARM64Memory ARM64Prefix ARM64Body ARM64Setup ARM64Return ARM64Trace ARM64Witness ARM64)
    ;;
  x86_64)
    suffix=X86_64
    archive=der-int-get-expected-2844573
    digest=eed24937290395ee48fa18c8c65dbc480b111d3844b25fa2f342d4c12a205e16
    isa_oleans="$trusted/put24-x86-3a1ce9d/oleans"
    isa_modules=(X86)
    proof_os=(linux windows macos)
    candidate=(X86_64Fetch X86_64Steps X86_64Memory X86_64Prefix X86_64Blocks X86_64Body
      X86_64Setup X86_64Return X86_64Trace X86_64Witness X86_64)
    ;;
  riscv64)
    suffix=RISCV64
    archive=der-int-get-expected-2844573
    digest=eed24937290395ee48fa18c8c65dbc480b111d3844b25fa2f342d4c12a205e16
    isa_oleans="$trusted/put24-riscv64-4d891dd/oleans"
    isa_modules=(LeanRV64D Sail Sail.olean)
    platform_models=(Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM)
    platform_proofs=(Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM)
    proof_os=(linux)
    candidate=(RISCV64Decode RISCV64Scalar RISCV64Access RISCV64Core RISCV64Values
      RISCV64Memory RISCV64Setup RISCV64Loops RISCV64Trace RISCV64Prefix RISCV64Return RISCV64Witness RISCV64Output RISCV64)
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

out=$(mktemp -d "${TMPDIR:-/tmp}/der-int-get-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"
cd "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version
printf '%s  %s\n' "$digest" "$trusted/$archive/source.tar" | sha256sum -c
tar -xf "$trusted/$archive/source.tar"
ethlib="$trusted/der-int-put-ethlib-c8ebfed/source.tar"
printf '%s  %s\n' 9025e628ee8728bcf727db3d8c57ac66249efbaa133107c7666196f3987cfbbe "$ethlib" | sha256sum -c
tar -xf "$ethlib"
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
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in "${platform_proofs[@]}"; do build_candidate "$module"; done
build_candidate Proofs/QuicDerIntPutReference
for module in Reference Baseline Control "${candidate[@]}"; do
  build_candidate "Proofs/QuicDerIntGet$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

cp "$repo/tests/runner/lean/CheckScoped.lean" .
for os in "${proof_os[@]}"; do
  lean --run CheckScoped.lean "Proofs.QuicDerIntGet$suffix" "Expected.QuicDerIntGet${suffix}Baseline" \
    "Quic.DerIntGet.$suffix.${os}_equal" "Quic.DerIntGet.$suffix.${os^}Expected" | sed -n '/^PASS/p'
done
if [[ $isa == riscv64 ]]; then
  decode=(image_partition decode_image fetch_extent fetch_decode)
  expected=(ImagePartitionExpected DecodeExpected FetchExtentExpected FetchDecodeExpected)
  for i in "${!decode[@]}"; do
    lean --run CheckScoped.lean Proofs.QuicDerIntGetRISCV64Decode Models.QuicDerIntGetRISCV64 \
      "Quic.DerIntGet.RISCV64.${decode[$i]}" "Quic.DerIntGet.RISCV64.${expected[$i]}" | sed -n '/^PASS/p'
  done
fi
timeout 600 leanchecker --fresh "Proofs.QuicDerIntGet$suffix"
printf 'PASS kernel replay %s\n' "$isa"

cat > Image.lean <<LEAN
import Models.QuicDerIntGet$suffix

def main (args : List String) : IO Unit := do
  IO.FS.writeBinFile args.head! ⟨Quic.DerIntGet.$suffix.image.toArray⟩
LEAN
lean --run Image.lean image.bin
images="$trusted/quic-der-int-get-images-f0cbbfc"
for os in "${proof_os[@]}"; do
  cmp image.bin "$images/$os-$isa.bin"
  printf 'PASS linked image %s-%s\n' "$os" "$isa"
done

cat > Registration.lean <<'LEAN'
import Expected.QuicDerIntGetBaseline

open Quic.DerIntGet
open Quic.Put24.Contract (Profile)

def main (_ : List String) : IO Unit := do
  let profiles : List (String × Profile) := [
    ("linux-x86_64", .linuxX86), ("windows-x86_64", .windowsX86), ("macos-x86_64", .macosX86),
    ("linux-arm64", .linuxArm), ("windows-arm64", .windowsArm), ("macos-arm64", .macosArm),
    ("linux-riscv64", .linuxRV)]
  for (name, profile) in profiles do
    let calls := linkedCalls profile
    if calls.length != 2 then
      throw (IO.userError s!"{name}: expected exactly two registered callers")
    IO.println s!"{name} {(linkedEntry profile).toNat} {calls[0]!.toNat} {calls[1]!.toNat}"
LEAN
lean --run Registration.lean > registration.tsv
python3 "$repo/tests/verification/check_der_int_get_linked.py" "$evidence" registration.tsv

cp "$repo/tests/runner/lean/QuicDerIntGetVectors.lean" .
lean --run QuicDerIntGetVectors.lean
sha256sum image.bin expected-oleans.sha256

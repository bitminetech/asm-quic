#!/usr/bin/env bash
# Rebuild an independently sealed expected closure, then check the candidate.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=${1:?usage: replay_der_int_put_scoped.sh ISA EVIDENCE_ROOT LEAN_BIN}
evidence=$(cd -- "${2:?missing evidence root}" && pwd)
lean_bin=$(cd -- "${3:?missing Lean bin directory}" && pwd)
trusted="$evidence/trusted"

case "$isa" in
  arm64)
    suffix=ARM64
    archive=der-int-put-expected-d76b720
    digest=794ce38091428927f1f09a2a7eecf4cbce267683d8fe13180cc2bf1470225f8b
    isa_oleans="$trusted/put24-arm64-f237434/oleans"
    isa_modules=(Arm64)
    proof_os=(linux windows macos)
    candidate=(ARM64Steps ARM64Memory ARM64Scan ARM64Header ARM64Copy ARM64Output ARM64Trace ARM64)
    ;;
  x86_64)
    suffix=X86_64
    archive=der-int-put-expected-d76b720
    digest=794ce38091428927f1f09a2a7eecf4cbce267683d8fe13180cc2bf1470225f8b
    isa_oleans="$trusted/put24-x86-3a1ce9d/oleans"
    isa_modules=(X86)
    proof_os=(linux windows macos)
    candidate=(X86_64Fetch X86_64Steps X86_64Blocks X86_64Scan X86_64Memory X86_64Header X86_64Copy X86_64Output X86_64Trace X86_64)
    ;;
  riscv64)
    suffix=RISCV64
    archive=der-int-put-expected-d76b720
    digest=794ce38091428927f1f09a2a7eecf4cbce267683d8fe13180cc2bf1470225f8b
    isa_oleans="$trusted/put24-riscv64-4d891dd/oleans"
    isa_modules=(LeanRV64D Sail Sail.olean)
    proof_os=(linux)
    candidate=(RISCV64Decode RISCV64Steps RISCV64Scan RISCV64Memory RISCV64Header RISCV64Copy RISCV64Output RISCV64Trace RISCV64)
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

out=$(mktemp -d "${TMPDIR:-/tmp}/der-int-put-$isa.XXXXXXXX")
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
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicDerIntPut Expected/QuicDerIntPutBaseline; do
  build "$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do build "Models/$module"; done
fi
build "Models/QuicDerIntPut$suffix"
build "Expected/QuicDerIntPut${suffix}Baseline"
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do build_candidate "Proofs/$module"; done
fi
for module in Reference Baseline "${candidate[@]}"; do
  build_candidate "Proofs/QuicDerIntPut$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

cp "$repo/tests/runner/lean/CheckScoped.lean" .
for os in "${proof_os[@]}"; do
  lean --run CheckScoped.lean "Proofs.QuicDerIntPut$suffix" "Expected.QuicDerIntPut${suffix}Baseline" \
    "$suffix.quic_der_int_put.${os}_equal" "Quic.DerIntPut.$suffix.${os^}Expected" | sed -n '/^PASS/p'
done
timeout 600 leanchecker --fresh "Proofs.QuicDerIntPut$suffix"
printf 'PASS kernel replay %s\n' "$isa"

cat > Image.lean <<LEAN
import Models.QuicDerIntPut$suffix

def main (args : List String) : IO Unit := do
  IO.FS.writeBinFile args.head! ⟨Quic.DerIntPut.$suffix.image.toArray⟩
LEAN
if [[ $isa == riscv64 ]]; then
  sed -i 's/Quic.DerIntPut.RISCV64.image.toArray/(Quic.DerIntPut.RISCV64.image.take Quic.DerIntPut.RISCV64.bodyLength).toArray/' Image.lean
  cat >> Image.lean <<'LEAN'
  IO.FS.writeBinFile args[1]! ⟨Quic.DerIntPut.RISCV64.image.toArray⟩
LEAN
fi
lean --run Image.lean image.bin fetch.bin
images="$trusted/quic-der-int-put-images-6e472f9"
for os in "${proof_os[@]}"; do
  cmp image.bin "$images/$os-$isa.bin"
  printf 'PASS linked image %s-%s\n' "$os" "$isa"
done
if [[ $isa == riscv64 ]]; then
  cmp fetch.bin "$images/linux-riscv64-fetch.bin"
  printf 'PASS linked RV64 fetch extent\n'
  sha256sum fetch.bin
fi

cat > Registration.lean <<'LEAN'
import Expected.QuicDerIntPutBaseline

open Quic.DerIntPut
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
python3 "$repo/tests/verification/check_der_int_put_linked.py" "$evidence" registration.tsv

cp "$repo/tests/runner/lean/QuicDerIntPutVectors.lean" .
lean --run QuicDerIntPutVectors.lean
sha256sum image.bin expected-oleans.sha256

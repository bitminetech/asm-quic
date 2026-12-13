#!/usr/bin/env bash
# Rebuild an independently sealed expected closure, then check the candidate.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=${1:?usage: replay_ext_understood_scoped.sh ISA EVIDENCE_ROOT LEAN_BIN}
evidence=$(cd -- "${2:?missing evidence root}" && pwd)
lean_bin=$(cd -- "${3:?missing Lean bin directory}" && pwd)
trusted="$evidence/trusted"

case "$isa" in
  arm64)
    suffix=ARM64
    archive=ext-understood-aligned-arm64-bf88a07
    digest=eba42b513e3adcb1aa93b384930db8585d110c90ff536797be94dbba6e7ffd03
    isa_oleans="$trusted/put24-arm64-f237434/oleans"
    isa_modules=(Arm64)
    proof_os=(linux windows macos)
    ;;
  x86_64)
    suffix=X86_64
    archive=ext-understood-aligned-x86_64-bf88a07
    digest=ea79a7225f3b3eeb84725f81b1b732de0053d6f14a0897bd71099fa1774efd56
    isa_oleans="$trusted/put24-x86-3a1ce9d/oleans"
    isa_modules=(X86)
    proof_os=(linux windows macos)
    ;;
  riscv64)
    suffix=RISCV64
    archive=ext-understood-aligned-riscv64-bf88a07
    digest=ee9dcb2d0b86a67cecdb750d8c06cbbb6af94db657b3feb81ee9948227c7d7f6
    isa_oleans="$trusted/put24-riscv64-4d891dd/oleans"
    isa_modules=(LeanRV64D Sail Sail.olean)
    proof_os=(linux)
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

replay_root=${TMPDIR:-$evidence/quic-ext-understood-aligned-agent}
mkdir -p "$replay_root"
out=$(mktemp -d "$replay_root/replay-$isa.XXXXXXXX")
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
  timeout -k 30s 20m lean -M 6000 -s 131072 -o "oleans/$module.olean" "$source"
}
build_candidate() {
  local module=$1
  local source="lean/$module.lean"
  test ! -e "$source"
  cp "$repo/$source" "$source"
  build "$module"
}

for module in Proofs/Baseline Reference/QuicExtUnderstood Requirements/QuicExtUnderstood \
  Expected/QuicPut24Contract Expected/QuicExtUnderstoodReference Expected/QuicExtUnderstoodBaseline; do
  build "$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do build "Models/$module"; done
fi
build "Models/QuicExtUnderstood$suffix"
build "Expected/QuicExtUnderstood${suffix}Baseline"
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in QuicExtUnderstoodReference QuicExtUnderstoodBaseline; do
  build_candidate "Proofs/$module"
done
if [[ $isa == riscv64 ]]; then
  for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM QuicExtUnderstoodRISCV64Decode \
    QuicExtUnderstoodRISCV64Steps; do
    build_candidate "Proofs/$module"
  done
fi
build_candidate "Proofs/QuicExtUnderstood$suffix"
sha256sum -c expected-oleans.sha256 >/dev/null
while IFS= read -r source; do
  cmp "$source" "$repo/$source"
done < <(tar -tf "$trusted/$archive/source.tar" | sed -n '/\.lean$/p')
printf 'PASS sealed expected artifacts unchanged\n'

cp "$repo/tests/runner/lean/CheckScoped.lean" .
timeout -k 30s 20m lean -M 6000 --run CheckScoped.lean Proofs.QuicExtUnderstoodReference Expected.QuicExtUnderstoodReference \
  Quic.ExtUnderstood.reference_correct Quic.ExtUnderstood.ReferenceExpected | sed -n '/^PASS/p'
for os in "${proof_os[@]}"; do
  timeout -k 30s 20m lean -M 6000 --run CheckScoped.lean "Proofs.QuicExtUnderstood$suffix" "Expected.QuicExtUnderstood${suffix}Baseline" \
    "Quic.ExtUnderstood.$suffix.${os}_equal" "Quic.ExtUnderstood.$suffix.${os^}Expected" | sed -n '/^PASS/p'
done
timeout -k 30s 20m leanchecker --fresh "Proofs.QuicExtUnderstood$suffix"
printf 'PASS kernel replay %s\n' "$isa"

cat > Image.lean <<LEAN
import Models.QuicExtUnderstood$suffix

open Quic.ExtUnderstood in
def main (args : List String) : IO Unit := do
  for (name, profile) in [
      ("linux-arm64", .linuxArm), ("macos-arm64", .macosArm), ("windows-arm64", .windowsArm),
      ("linux-x86_64", .linuxX86), ("macos-x86_64", .macosX86), ("windows-x86_64", .windowsX86),
      ("linux-riscv64", .linuxRV)] do
    IO.println s!"{name} {(linkedEntry profile).toNat} {(linkedCall profile).toNat}"
  IO.FS.writeBinFile args.head! ⟨Quic.ExtUnderstood.$suffix.image.toArray⟩
LEAN
if [[ $isa == riscv64 ]]; then
  sed -i 's/Quic.ExtUnderstood.RISCV64.image.toArray/(Quic.ExtUnderstood.RISCV64.image.take Quic.ExtUnderstood.RISCV64.bodyLength).toArray/' Image.lean
  sed -i '/IO.FS.writeBinFile/a\  IO.FS.writeBinFile args[1]! ⟨Quic.ExtUnderstood.RISCV64.image.toArray⟩' Image.lean
fi
lean -M 6000 --run Image.lean image.bin fetch.bin > model-binding.txt
receipt="$evidence/integration/quic-ext-understood-linked-4250719.json"
printf '%s  %s\n' a8703251f5c2a5bcb1c4f11f336e8b5d98f40d66b2adb1c1c7f9bb1013157589 "$receipt" | sha256sum -c
python3 -B -E - "$receipt" > linked-binding.txt <<'PYTHON'
import json
import sys

with open(sys.argv[1]) as receipt:
    for name, info in json.load(receipt).items():
        call, = info["calls"]
        print(name, info["entry"], call["site"])
PYTHON
diff -u <(LC_ALL=C sort model-binding.txt) <(LC_ALL=C sort linked-binding.txt)
printf 'PASS model entry and call addresses for seven profiles\n'
images="$trusted/quic-ext-understood-images-4250719"
for os in "${proof_os[@]}"; do
  cmp image.bin "$images/$os-$isa.bin"
  printf 'PASS linked image %s-%s\n' "$os" "$isa"
done
if [[ $isa == riscv64 ]]; then
  cmp fetch.bin "$images/linux-riscv64-fetch.bin"
  printf 'PASS linked RV64 fetch extent\n'
fi

cp "$repo/tests/runner/lean/QuicExtUnderstoodVectors.lean" .
lean --run QuicExtUnderstoodVectors.lean
sha256sum image.bin expected-oleans.sha256

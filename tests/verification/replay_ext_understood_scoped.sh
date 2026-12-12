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
    archive=ext-understood-arm64-4ea2588
    digest=b0c0cd2c436a304c80b3a3036398f1f3868833ac008b2dfa9c56fadd05e98898
    isa_oleans="$trusted/put24-arm64-f237434/oleans"
    isa_modules=(Arm64)
    proof_os=(linux windows macos)
    ;;
  x86_64)
    suffix=X86_64
    archive=ext-understood-x86_64-4ea2588
    digest=9a39c7c1c47c40b267e834107a491615dc4580590eb66e231500e9737f7286d8
    isa_oleans="$trusted/put24-x86-3a1ce9d/oleans"
    isa_modules=(X86)
    proof_os=(linux windows macos)
    ;;
  riscv64)
    suffix=RISCV64
    archive=ext-understood-riscv64-4ea2588
    digest=a288c1bffa3b2e11b493185b19226902213b5754d1d4439822c618b00f48fda5
    isa_oleans="$trusted/put24-riscv64-4d891dd/oleans"
    isa_modules=(LeanRV64D Sail Sail.olean)
    proof_os=(linux)
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

replay_root=${TMPDIR:-$evidence/quic-ext-understood-agent}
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
  lean -s 131072 -o "oleans/$module.olean" "$source"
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
printf 'PASS sealed expected artifacts unchanged\n'

cp "$repo/tests/runner/lean/CheckScoped.lean" .
lean --run CheckScoped.lean Proofs.QuicExtUnderstoodReference Expected.QuicExtUnderstoodReference \
  Quic.ExtUnderstood.reference_correct Quic.ExtUnderstood.ReferenceExpected | sed -n '/^PASS/p'
for os in "${proof_os[@]}"; do
  lean --run CheckScoped.lean "Proofs.QuicExtUnderstood$suffix" "Expected.QuicExtUnderstood${suffix}Baseline" \
    "Quic.ExtUnderstood.$suffix.${os}_equal" "Quic.ExtUnderstood.$suffix.${os^}Expected" | sed -n '/^PASS/p'
done
leanchecker --fresh "Proofs.QuicExtUnderstood$suffix"
printf 'PASS kernel replay %s\n' "$isa"

cat > Image.lean <<LEAN
import Models.QuicExtUnderstood$suffix

def main (args : List String) : IO Unit := do
  IO.FS.writeBinFile args.head! ⟨Quic.ExtUnderstood.$suffix.image.toArray⟩
LEAN
if [[ $isa == riscv64 ]]; then
  sed -i 's/Quic.ExtUnderstood.RISCV64.image.toArray/(Quic.ExtUnderstood.RISCV64.image.take Quic.ExtUnderstood.RISCV64.bodyLength).toArray/' Image.lean
  sed -i '/IO.FS.writeBinFile/a\  IO.FS.writeBinFile args[1]! ⟨Quic.ExtUnderstood.RISCV64.image.toArray⟩' Image.lean
fi
lean --run Image.lean image.bin fetch.bin
images="$trusted/quic-ext-understood-images-f967530"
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

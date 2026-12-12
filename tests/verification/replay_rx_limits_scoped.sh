#!/usr/bin/env bash
# Rebuild an independently sealed expected closure, then check the candidate.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=${1:?usage: replay_rx_limits_scoped.sh ISA EVIDENCE_ROOT LEAN_BIN}
evidence=$(cd -- "${2:?missing evidence root}" && pwd)
lean_bin=$(cd -- "${3:?missing Lean bin directory}" && pwd)
trusted="$evidence/trusted"

models=()
platform_proofs=()
path_proofs=()
case "$isa" in
  arm64)
    suffix=ARM64
    archive=rx-limits-arm64-263849c
    digest=b90f51c4b182c52110659c4596b82773d1500ff29ce1b04a705e7a6ffb337cca
    isa_oleans="$trusted/put24-arm64-f237434/oleans"
    isa_modules=(Arm64)
    proof_os=(linux windows macos)
    parts=(Steps Flags Memory Plan Fetch Walk Results Execution)
    ;;
  x86_64)
    suffix=X86_64
    archive=rx-limits-x86-c520e76
    digest=cc0e071dd786be724c6764707c6b6bedc106e74e7d59c7b15dec9f4308604b36
    isa_oleans="$trusted/put24-x86-3a1ce9d/oleans"
    isa_modules=(X86)
    proof_os=(linux windows macos)
    parts=(Fetch Steps Memory Flags Walk Plan Results Run Execution)
    ;;
  riscv64)
    suffix=RISCV64
    archive=rx-limits-rv-f2613eb
    digest=f86575877c2649c93b6342e5d0ea9f93970a60a497d0a5ff0ce3d69278a20420
    isa_oleans="$trusted/put24-riscv64-4d891dd/oleans"
    isa_modules=(Sail.olean Sail LeanRV64D)
    proof_os=(linux)
    models=(RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM)
    platform_proofs=("${models[@]}")
    parts=(Decode Fetch Steps Registers Control Plan Walk Scalar Memory Results Guarantees View Symbolic)
    path_proofs=(PlainPaths UnsetPaths KnownPaths CreditPaths)
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

out=$(mktemp -d "${TMPDIR:-/tmp}/rx-limits-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"
cd "$out"
printf '%s  %s\n' 1d33c306c5866b7485464bc3b900a68faab834dc5f77def6333b74286dbf3db6 \
  "$trusted/rx-limits-reference-bc72f33/source.tar" | sha256sum -c
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version
printf '%s  %s\n' "$digest" "$trusted/$archive/source.tar" | sha256sum -c
tar -xf "$trusted/$archive/source.tar"
for source in \
  lean/Expected/QuicRxLimitsReference.lean \
  lean/Reference/QuicRxLimits.lean lean/Requirements/QuicRxLimits.lean; do
  tar -xOf "$trusted/rx-limits-reference-bc72f33/source.tar" "$source" | cmp - "$source"
done
mkdir oleans
for module in "${isa_modules[@]}"; do cp -a "$isa_oleans/$module" oleans/; done

build() {
  local module=$1 source=${2:-lean/$1.lean}
  mkdir -p "oleans/${module%/*}"
  lean -j2 -M 14000 -s 131072 -o "oleans/$module.olean" "$source"
}
build_candidate() {
  local module=$1
  local source="lean/$module.lean"
  test ! -e "$source"
  cp "$repo/$source" "$source"
  build "$module"
}

test "$(git -C "$trusted/ethlib-c8ebfed" rev-parse HEAD)" = c8ebfeda63e6603abb6e4db4531f2888bc6b49ec
for module in EthLib/Base/ByteOrder EthLib/Networking/Quic/Varint; do
  source="lean/Imports/ethlib/$module.lean"
  cmp "$trusted/ethlib-c8ebfed/$module.lean" "$source"
  build "$module" "$source"
done
printf 'PASS pinned ETHLIB source bytes\n'

for module in Proofs/Baseline Reference/QuicRxLimits Requirements/QuicRxLimits \
  Expected/QuicPut24Contract Expected/QuicRxLimitsReference Expected/QuicRxLimitsBaseline; do
  build "$module"
done
for module in "${models[@]}"; do
  build "Models/$module"
done
build "Models/QuicRxLimits$suffix"
build "Expected/QuicRxLimits${suffix}Baseline"
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in QuicRxLimitsReference QuicRxLimitsArithmetic QuicRxLimitsGeometry; do
  build_candidate "Proofs/$module"
done
for module in "${platform_proofs[@]}"; do
  build_candidate "Proofs/$module"
done
for part in "${parts[@]}"; do
  build_candidate "Proofs/QuicRxLimits$suffix$part"
done
if (( ${#path_proofs[@]} > 0 )); then
  path_builds=()
  for part in "${path_proofs[@]}"; do
    build_candidate "Proofs/QuicRxLimits$suffix$part" &
    path_builds+=("$!")
  done
  failed=0
  for pid in "${path_builds[@]}"; do
    wait "$pid" || failed=1
  done
  (( failed == 0 ))
  build_candidate "Proofs/QuicRxLimits${suffix}Execution"
fi
build_candidate "Proofs/QuicRxLimits$suffix"
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

cp "$repo/tests/runner/lean/CheckScoped.lean" .
lean --run CheckScoped.lean Proofs.QuicRxLimitsReference Expected.QuicRxLimitsReference \
  Quic.RxLimits.reference_expected Quic.RxLimits.ReferenceExpected | sed -n '/^PASS/p'
for os in "${proof_os[@]}"; do
  lean --run CheckScoped.lean "Proofs.QuicRxLimits$suffix" "Expected.QuicRxLimits${suffix}Baseline" \
    "Quic.RxLimits.$suffix.${os}_equal" "Quic.RxLimits.$suffix.${os^}Expected" | sed -n '/^PASS/p'
done
leanchecker --fresh "Proofs.QuicRxLimits$suffix" > kernel.log
printf 'PASS kernel replay %s\n' "$isa"

cat > Image.lean <<LEAN
import Models.QuicRxLimits$suffix

def main (args : List String) : IO Unit := do
  IO.FS.writeBinFile args.head! ⟨Quic.RxLimits.$suffix.image.toArray⟩
LEAN
lean --run Image.lean image.bin
images="$trusted/quic-rx-limits-images-704ff90"
for os in "${proof_os[@]}"; do
  if [[ $isa == riscv64 ]]; then
    cmp image.bin "$images/$os-$isa-fetch.bin"
    head -c 110 image.bin | cmp - "$images/$os-$isa.bin"
  else
    cmp image.bin "$images/$os-$isa.bin"
  fi
  printf 'PASS linked image %s-%s\n' "$os" "$isa"
done
mkdir -p tests/verification
cp "$repo/tests/verification/quic_rx_limits_vectors.tsv" tests/verification/
lean --run "$repo/tests/runner/lean/QuicRxLimitsVectors.lean"

sha256sum image.bin expected-oleans.sha256

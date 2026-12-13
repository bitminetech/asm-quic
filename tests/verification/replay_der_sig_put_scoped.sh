#!/usr/bin/env bash
# Build the separately sealed reference and expected statements before the proof.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=${1:?usage: replay_der_sig_put_scoped.sh ISA EVIDENCE_ROOT LEAN_BIN}
evidence=$(cd -- "${2:?missing evidence root}" && pwd)
lean_bin=$(cd -- "${3:?missing Lean bin directory}" && pwd)
trusted="$evidence/trusted"

ram_models=()
ram_proofs=()
expected_seal=der-sig-put-expected-838b366
expected_checksum=334f1c3cb4e9e9686b3894d6a781bbfbe40c8c366205ca038e275d5be3aaae92

case "$isa" in
  arm64)
    suffix=ARM64
    vm_oleans=("$trusted/put24-arm64-f237434/oleans/Arm64")
    profiles=(linux windows macos)
    integers=(ARM64Steps ARM64Memory ARM64Scan ARM64Header ARM64Copy ARM64Output ARM64Trace ARM64)
    signatures=(ARM64Execution ARM64Memory ARM64Steps ARM64Prologue ARM64Call ARM64Integer
      ARM64First ARM64Middle ARM64Second ARM64Trace ARM64Finish ARM64Ready ARM64Parts
      ARM64Frame ARM64Result ARM64)
    ;;
  x86_64)
    suffix=X86_64
    vm_oleans=("$trusted/put24-x86-3a1ce9d/oleans/X86")
    profiles=(linux windows macos)
    integers=(X86_64Fetch X86_64Steps X86_64Blocks X86_64Scan X86_64Memory X86_64Header
      X86_64Copy X86_64Output X86_64Trace X86_64)
    signatures=(X86_64Execution X86_64Steps X86_64Memory X86_64Call X86_64Prologue
      X86_64Integer X86_64Middle X86_64Second X86_64Finish X86_64Parts X86_64Ready
      X86_64Frame X86_64Result X86_64Trace X86_64)
    ;;
  riscv64)
    suffix=RISCV64
    vm_oleans=("$trusted/put24-riscv64-4d891dd/oleans/"{LeanRV64D,Sail,Sail.olean})
    profiles=(linux)
    ram_models=(Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM)
    ram_proofs=(Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM)
    integers=(RISCV64Decode RISCV64Steps RISCV64Scan RISCV64Memory RISCV64Header
      RISCV64Copy RISCV64Output RISCV64Trace RISCV64)
    signatures=(RISCV64Decode RISCV64Execution RISCV64Lift RISCV64Scalar RISCV64Memory
      RISCV64State RISCV64RAM RISCV64Prologue RISCV64Translation RISCV64Call RISCV64Integer
      RISCV64Presence RISCV64Middle RISCV64Finish RISCV64Parts RISCV64Result RISCV64Trace RISCV64)
    expected_seal=der-sig-put-expected-87f8d70
    expected_checksum=ea60a963517885e9e18413431bcd8fc9a669f82b81e74bd0153e880fb8d97c0e
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

audit=$(mktemp -d "${TMPDIR:-/tmp}/der-sig-put-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$audit"
cd "$audit"
export PATH="$lean_bin:$PATH" LEAN_PATH="$audit/oleans"
lean --version

extract() {
  local lock=$1 checksum=$2 archive="$trusted/$1/source.tar"
  printf '%s  %s\n' "$checksum" "$archive" | sha256sum -c
  tar -xf "$archive"
}
extract der-sig-put-callee-a594c90 c238ae635ec027b419ca737d5183eb09f0173360c00dc81b7f02a67a16bcb2dc
python3 "$repo/tests/runner/rebind_der_int_put_for_der_sig_put.py" \
  "$evidence/integration/quic-der-sig-put-linked-a594c90.json" \
  "$trusted/der-int-put-expected-d76b720/source.tar" rebound.lean
cmp rebound.lean lean/Expected/QuicDerIntPutBaseline.lean
printf 'PASS exact build-specific INTEGER coordinates\n'
extract der-sig-put-reference-1157b10 07c1ff12cdabcbc8695b105aa0bc97b62e8bc6a3037e405ff9a93954181352f5
cp lean/Reference/QuicDerSigPut.lean reference.lean
extract "$expected_seal" "$expected_checksum"
cmp reference.lean lean/Reference/QuicDerSigPut.lean
extract der-int-put-ethlib-c8ebfed 9025e628ee8728bcf727db3d8c57ac66249efbaa133107c7666196f3987cfbbe
mkdir oleans
cp -a "${vm_oleans[@]}" oleans/

build() {
  local module=$1 source=${2:-lean/$1.lean}
  mkdir -p "oleans/${module%/*}"
  timeout 240 lean -M 6000 -s 131072 -o "oleans/$module.olean" "$source"
}

candidate() {
  local module=$1 source="lean/$1.lean"
  test ! -e "$source"
  cp "$repo/$source" "$source"
  build "$module"
}

for module in EthLib/Base/ByteOrder EthLib/Serialization/Der; do
  cmp "$module.lean" "$trusted/ethlib-c8ebfed/$module.lean"
  build "$module" "$module.lean"
done
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicDerIntPut Expected/QuicDerIntPutBaseline \
    "${ram_models[@]}" "Models/QuicDerIntPut$suffix" "Expected/QuicDerIntPut${suffix}Baseline" \
    Reference/QuicDerSigPut Expected/QuicDerSigPutBaseline Expected/QuicDerSigPutLinked \
    "Models/QuicDerSigPut$suffix" "Expected/QuicDerSigPut${suffix}Baseline"; do
  build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in "${ram_proofs[@]}"; do
  candidate "$module"
done
for module in Reference Baseline "${integers[@]}"; do
  candidate "Proofs/QuicDerIntPut$module"
done
for module in Reference Geometry Baseline "${signatures[@]}"; do
  candidate "Proofs/QuicDerSigPut$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

cp "$repo/tests/runner/lean/CheckScoped.lean" .
for profile in "${profiles[@]}"; do
  timeout 120 lean -M 6000 --run CheckScoped.lean "Proofs.QuicDerSigPut$suffix" \
    "Expected.QuicDerSigPut${suffix}Baseline" "Quic.DerSigPut.$suffix.${profile}_equal" \
    "Quic.DerSigPut.$suffix.${profile^}Expected" | tee "statement-$profile.log" | sed -n '/^PASS/p'
done
timeout 300 leanchecker --fresh "Proofs.QuicDerSigPut$suffix"
printf 'PASS kernel replay %s\n' "$isa"

cat > Image.lean <<LEAN
import Models.QuicDerSigPut$suffix

def main : IO Unit := do
  IO.FS.writeBinFile "image.bin" ⟨Quic.DerSigPut.image$suffix.toArray⟩
  IO.FS.writeBinFile "integer.bin" ⟨Quic.DerIntPut.$suffix.image.toArray⟩
LEAN
lean --run Image.lean
if [[ "$isa" == riscv64 ]]; then
  cat > Fetch.lean <<'LEAN'
import Expected.QuicDerSigPutRISCV64Baseline

def main : IO Unit := do
  IO.FS.writeBinFile "wrapper-fetch.bin" ⟨Quic.DerSigPut.RISCV64.registered.image.toArray⟩
  IO.FS.writeBinFile "integer-fetch.bin" ⟨(Quic.DerIntPut.RISCV64.fetchBytes.map UInt8.ofBitVec).toArray⟩
LEAN
  lean --run Fetch.lean
  cmp wrapper-fetch.bin "$trusted/quic-der-sig-put-images-a594c90/linux-riscv64-fetch.bin"
  cmp integer-fetch.bin "$trusted/quic-der-int-put-images-6e472f9/linux-riscv64-fetch.bin"
  cmp integer.bin integer-fetch.bin
  head -c 82 integer-fetch.bin > integer-body.bin
  mv integer-body.bin integer.bin
  printf 'PASS exact linked RISC-V fetch images and padding\n'
  sha256sum wrapper-fetch.bin integer-fetch.bin
fi
printf '%s  %s\n' \
  82e97be17a1adfd76c2d379ebb57f184d8ab1425984123b8819d13343c3fa933 "$trusted/artifacts-a594c90/runners.json" \
  3d67017533e0f33f15961209c9b3b4da67d9bd17aeba9fae2767782b87dd989f \
  "$evidence/integration/quic-der-sig-put-linked-a594c90.json" | sha256sum -c
for profile in "${profiles[@]}"; do
  cmp image.bin "$trusted/quic-der-sig-put-images-a594c90/$profile-$isa.bin"
  cmp integer.bin "$trusted/quic-der-int-put-images-6e472f9/$profile-$isa.bin"
  printf 'PASS exact linked wrapper and integer images %s-%s\n' "$profile" "$isa"
done
cp "$repo/tests/runner/lean/QuicDerSigPutVectors.lean" .
lean -M 6000 QuicDerSigPutVectors.lean
printf 'PASS ETHLIB reference vectors\n'
sha256sum image.bin integer.bin expected-oleans.sha256

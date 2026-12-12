#!/usr/bin/env bash
# Rebuild the independently sealed receive-credit closure and check the candidate.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_stream_credit_scoped.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR [arm64|x86_64|riscv64]}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
trusted=$evidence/trusted
lane=${4:-arm64}
sealed_commit=7caf89b
profiles=(linux macos windows)
case "$lane" in
    arm64)
        suffix=ARM64
        model_root=Arm64
        isa="$trusted/put24-arm64-f237434/oleans"
        sealed=a3554abd321ec5c0499ce095c25cfe6e35aea71fb2cfa0b362725836655e2f3d
        ;;
    x86_64)
        suffix=X86_64
        model_root=X86
        isa="$trusted/put24-x86-3a1ce9d/oleans"
        sealed=d0f6179770aeb8c4735ea403896a1bb673cddb2d9861cd9ab98c675f7809f5ee
        ;;
    riscv64)
        suffix=RISCV64
        model_root=LeanRV64D
        isa="$trusted/put24-riscv64-4d891dd/oleans"
        sealed_commit=1e17517
        sealed=e62089256a1deefbddd50bd5a313104730f358726a64cc776636552c98ef23e7
        profiles=(linux)
        ;;
    *)
        printf 'unsupported ISA %s\n' "$lane" >&2
        exit 2
        ;;
esac
archive="$trusted/stream-credit-$lane-$sealed_commit/source.tar"

mkdir "$out"
cd "$out"
out=$PWD
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version
printf '%s  %s\n' "$sealed" "$archive" | sha256sum -c
tar -xf "$archive"
mkdir oleans
cp -a "$isa/$model_root" oleans/
if [[ $lane == riscv64 ]]; then
    cp -a "$isa/Sail" "$isa/Sail.olean" oleans/
fi

build() {
    local module=$1 src=${2:-lean/$1.lean}
    mkdir -p "oleans/${module%/*}"
    lean -s 131072 -o "oleans/$module.olean" "$src"
}

ethlib=$trusted/ethlib-c8ebfed
for module in EthLib/Base/ByteOrder EthLib/Networking/Quic/Varint; do
    mkdir -p "oleans/${module%/*}"
    (cd "$ethlib" && lean -s 131072 -o "$out/oleans/$module.olean" "$module.lean")
done
if [[ $lane == riscv64 ]]; then
    for part in LinuxRAM StableRAM WordRAM; do
        build "Models/RISCV64$part"
    done
fi
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicStreamCredit \
    Requirements/QuicStreamCredit Expected/QuicStreamCreditReference Expected/QuicStreamCreditBaseline \
    "Models/QuicStreamCredit$suffix" "Expected/QuicStreamCredit${suffix}Baseline"; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

if [[ $lane == riscv64 ]]; then
    helpers=(Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM)
    parts=(RISCV64 RISCV64Steps RISCV64Data RISCV64Scalar RISCV64Guard RISCV64Math RISCV64Loads
        RISCV64Memory RISCV64Commit RISCV64Run RISCV64Result RISCV64Equal)
else
    helpers=()
    parts=("$suffix" "${suffix}Steps" "${suffix}Guard" "${suffix}Math" "${suffix}Loads"
        "${suffix}Memory" "${suffix}Commit" "${suffix}Stages" "${suffix}Frame" "${suffix}Run" "${suffix}Equal")
fi
candidate_modules=("${helpers[@]}")
for part in Reference Arithmetic Baseline "${parts[@]}"; do
    candidate_modules+=("Proofs/QuicStreamCredit$part")
done
for module in "${candidate_modules[@]}"; do
    source=lean/$module.lean
    test ! -e "$source"
    cp "$repo/$source" "$source"
    build "$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

checker=$repo/tests/runner/lean/CheckScoped.lean
lean --run "$checker" Proofs.QuicStreamCreditReference Expected.QuicStreamCreditReference \
    Quic.StreamCredit.reference_expected Quic.StreamCredit.ReferenceExpected | sed -n '/^PASS/p'
for os in "${profiles[@]}"; do
    lean --run "$checker" "Proofs.QuicStreamCredit${suffix}Equal" "Expected.QuicStreamCredit${suffix}Baseline" \
        "Quic.StreamCredit.$suffix.${os}_equal" "Quic.StreamCredit.$suffix.${os^}Expected" | sed -n '/^PASS/p'
done
leanchecker --fresh "Proofs.QuicStreamCredit${suffix}Equal"
printf 'PASS kernel replay %s\n' "$lane"

cat > Image.lean <<LEAN
import Models.QuicStreamCredit$suffix

def main : IO Unit :=
  IO.FS.writeBinFile "image.bin" ⟨Quic.StreamCredit.$suffix.image.toArray⟩
LEAN
lean --run Image.lean
for os in "${profiles[@]}"; do
    linked="$trusted/quic-stream-credit-images-4f59fa1/$os-$lane"
    if [[ $lane == riscv64 ]]; then
        cmp image.bin "$linked-fetch.bin"
        head -c 136 image.bin > symbol.bin
        cmp symbol.bin "$linked.bin"
    else
        cmp image.bin "$linked.bin"
    fi
    printf 'PASS linked instruction bytes %s-%s\n' "$os" "$lane"
done

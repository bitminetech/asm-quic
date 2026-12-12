#!/usr/bin/env bash
# Rebuild the sealed expected modules before loading candidate proofs.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_assign_ids_scoped.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR [arm64|x86_64|riscv64]}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
trusted=$evidence/trusted
expected="$trusted/assign-ids-expected-9eb4c18/source.tar"
eth="$trusted/assign-ids-ethlib-c8ebfed/source.tar"

lane=${4:-arm64}
profiles=(linux macos windows)
case "$lane" in
    arm64) suffix=ARM64; isa=put24-arm64-f237434; model=Arm64 ;;
    x86_64) suffix=X86_64; isa=put24-x86-3a1ce9d; model=X86 ;;
    riscv64) suffix=RISCV64; isa=put24-riscv64-4d891dd; model=LeanRV64D; profiles=(linux) ;;
    *) printf 'Unsupported ISA: %s\n' "$lane" >&2; exit 2 ;;
esac

mkdir -- "$out"
cd -- "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD/oleans"
lean --version
printf '%s  %s\n' \
    9b729851f4e0fd9d7e5245af9c11b7225a30cb10200aa4ebb2ad3fc743d209f7 "$expected" \
    e6f0224156e6f9f189655b6baca9b71db58e4f9bd7d97e93ffa27c9a83252629 "$eth" | sha256sum -c
tar -xf "$expected"
mkdir eth oleans
tar -xf "$eth" -C eth
cp -a "$trusted/$isa/oleans/$model" oleans/
if [[ $lane == riscv64 ]]; then
    cp -a "$trusted/$isa/oleans/"{Sail,Sail.olean} oleans/
fi

build() {
    local module=$1 source=${2:-lean/$1.lean}
    mkdir -p "oleans/${module%/*}"
    lean -M 6000 -o "oleans/$module.olean" "$source"
}

for module in EthLib/Base/{ByteOrder,Bytes} EthLib/Networking/Encoding/ByteReader \
    EthLib/Networking/Quic/{Varint,Wire,Packet,Frame}; do
    build "$module" "eth/$module.lean"
done
if [[ $lane == riscv64 ]]; then
    for part in LinuxRAM StableRAM WordRAM; do
        build "Models/RISCV64$part"
    done
fi
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicAssignIDs \
    Requirements/QuicAssignIDs Expected/QuicAssignIDsBaseline "Models/QuicAssignIDs$suffix" \
    "Expected/QuicAssignIDs${suffix}Baseline"; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

modules=(Reference/QuicStreamCredit Requirements/QuicStreamCredit \
    Expected/QuicStreamCreditReference Expected/QuicStreamCreditBaseline "Models/QuicStreamCredit$suffix" \
    "Expected/QuicStreamCredit${suffix}Baseline" Proofs/QuicStreamCreditReference \
    Proofs/QuicStreamCreditArithmetic Proofs/QuicStreamCreditBaseline "Proofs/QuicStreamCredit$suffix" \
    "Proofs/QuicStreamCredit${suffix}Steps")
case "$lane" in
    arm64)
        modules+=(Proofs/QuicStreamCreditARM64Memory)
        parts=(ARM64Fetch ARM64Steps ARM64Setup ARM64Branches ARM64Scan ARM64Commit
            ARM64Memory ARM64Loop ARM64Output ARM64Safety ARM64Equal)
        ;;
    riscv64)
        modules=(Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM)
        parts=(RISCV64Fetch RISCV64Steps RISCV64Data RISCV64Scalar RISCV64Setup
            RISCV64Memory RISCV64Scan RISCV64Commit RISCV64Control RISCV64Image
            RISCV64Loop RISCV64Output RISCV64Safety RISCV64Equal)
        ;;
    x86_64)
        for part in Guard Math Loads Memory; do
            modules+=("Proofs/QuicStreamCreditX86_64$part")
        done
        parts=(X86Fetch X86Setup X86Memory X86Output X86Branch X86Scan X86Select
            X86Commit X86Loop X86Safety X86ABI X86_64Equal)
        ;;
esac
for part in Reference Scan Geometry Access Words Equal "${parts[@]}"; do
    modules+=("Proofs/QuicAssignIDs$part")
done
for module in "${modules[@]}"; do
    source="lean/$module.lean"
    test ! -e "$source"
    mkdir -p "${source%/*}"
    cp "$repo/$source" "$source"
    build "$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed %s expected artifacts unchanged\n' "$lane"

for profile in "${profiles[@]}"; do
    lean --run "$repo/tests/runner/lean/CheckScoped.lean" \
        "Proofs.QuicAssignIDs${suffix}Equal" "Expected.QuicAssignIDs${suffix}Baseline" \
        "Quic.AssignIDs.$suffix.${profile}_equal" "Quic.AssignIDs.$suffix.${profile^}Expected" | sed -n '/^PASS/p'
done
leanchecker --fresh "Proofs.QuicAssignIDs${suffix}Equal"
printf 'PASS kernel replay %s\n' "$lane"

cat > Image.lean <<LEAN
import Models.QuicAssignIDs$suffix

def main : IO Unit :=
  IO.FS.writeBinFile "image.bin" ⟨Quic.AssignIDs.$suffix.image.toArray⟩
LEAN
lean --run Image.lean
for profile in "${profiles[@]}"; do
    linked="$trusted/quic-assign-ids-images-693505e/$profile-$lane"
    if [[ $lane == riscv64 ]]; then
        cmp image.bin "$linked-fetch.bin"
        head -c 88 image.bin > body.bin
        cmp body.bin "$linked.bin"
    else
        cmp image.bin "$linked.bin"
    fi
    printf 'PASS linked instruction bytes %s-%s\n' "$profile" "$lane"
done
lean "$repo/tests/verification/QuicAssignIDsReferenceVectors.lean"
printf 'PASS reference vectors\n'

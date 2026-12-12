#!/usr/bin/env bash
# Rebuild the sealed ARM64 expected modules before loading candidate proofs.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_assign_ids_arm64.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
trusted=$evidence/trusted
expected="$trusted/assign-ids-expected-c892e69/source.tar"
eth="$trusted/assign-ids-ethlib-c8ebfed/source.tar"

mkdir -- "$out"
cd -- "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD/oleans"
lean --version
printf '%s  %s\n' \
    08dcfcca516f859a36e3833538726de94f64169af2fa7f13475c7a24b0e66195 "$expected" \
    e6f0224156e6f9f189655b6baca9b71db58e4f9bd7d97e93ffa27c9a83252629 "$eth" | sha256sum -c
tar -xf "$expected"
mkdir eth oleans
tar -xf "$eth" -C eth
cp -a "$trusted/put24-arm64-f237434/oleans/Arm64" oleans/

build() {
    local module=$1 source=${2:-lean/$1.lean}
    mkdir -p "oleans/${module%/*}"
    lean -o "oleans/$module.olean" "$source"
}

for module in EthLib/Base/{ByteOrder,Bytes} EthLib/Networking/Encoding/ByteReader \
    EthLib/Networking/Quic/{Varint,Wire,Packet,Frame}; do
    build "$module" "eth/$module.lean"
done
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicAssignIDs \
    Requirements/QuicAssignIDs Expected/QuicAssignIDsBaseline Models/QuicAssignIDsARM64 \
    Expected/QuicAssignIDsARM64Baseline; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

modules=(Reference/QuicStreamCredit Requirements/QuicStreamCredit \
    Expected/QuicStreamCreditReference Expected/QuicStreamCreditBaseline Models/QuicStreamCreditARM64 \
    Expected/QuicStreamCreditARM64Baseline Proofs/QuicStreamCreditReference Proofs/QuicStreamCreditArithmetic \
    Proofs/QuicStreamCreditBaseline Proofs/QuicStreamCreditARM64 \
    Proofs/QuicStreamCreditARM64Steps Proofs/QuicStreamCreditARM64Memory)
for part in Reference Scan Geometry Access Words Equal ARM64Fetch ARM64Steps ARM64Setup ARM64Branches \
    ARM64Scan ARM64Commit ARM64Memory ARM64Loop ARM64Output ARM64Safety ARM64Equal; do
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
printf 'PASS sealed ARM64 expected artifacts unchanged\n'

for profile in linux macos windows; do
    lean --run "$repo/tests/runner/lean/CheckScoped.lean" \
        Proofs.QuicAssignIDsARM64Equal Expected.QuicAssignIDsARM64Baseline \
        "Quic.AssignIDs.ARM64.${profile}_equal" "Quic.AssignIDs.ARM64.${profile^}Expected" | sed -n '/^PASS/p'
done
leanchecker --fresh Proofs.QuicAssignIDsARM64Equal
printf 'PASS kernel replay ARM64\n'

cat > Image.lean <<'LEAN'
import Models.QuicAssignIDsARM64

def main : IO Unit :=
  IO.FS.writeBinFile "image.bin" ⟨Quic.AssignIDs.ARM64.image.toArray⟩
LEAN
lean --run Image.lean
for profile in linux macos windows; do
    cmp image.bin "$trusted/quic-assign-ids-images-693505e/$profile-arm64.bin"
    printf 'PASS linked instruction bytes %s-arm64\n' "$profile"
done
lean "$repo/tests/verification/QuicAssignIDsReferenceVectors.lean"
printf 'PASS reference vectors\n'

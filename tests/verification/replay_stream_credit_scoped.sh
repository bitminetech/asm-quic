#!/usr/bin/env bash
# Rebuild the independently sealed receive-credit closure and check the candidate.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_stream_credit_scoped.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
trusted=$evidence/trusted
archive=$trusted/stream-credit-arm64-7caf89b/source.tar
isa=$trusted/put24-arm64-f237434/oleans

mkdir "$out"
cd "$out"
out=$PWD
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version
printf '%s  %s\n' a3554abd321ec5c0499ce095c25cfe6e35aea71fb2cfa0b362725836655e2f3d "$archive" | sha256sum -c
tar -xf "$archive"
mkdir oleans
cp -a "$isa/Arm64" oleans/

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
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicStreamCredit \
    Requirements/QuicStreamCredit Expected/QuicStreamCreditReference Expected/QuicStreamCreditBaseline \
    Models/QuicStreamCreditARM64 Expected/QuicStreamCreditARM64Baseline; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for part in Reference Arithmetic Baseline ARM64 ARM64Steps ARM64Guard ARM64Math ARM64Loads \
    ARM64Memory ARM64Commit ARM64Stages ARM64Frame ARM64Run ARM64Equal; do
    module=Proofs/QuicStreamCredit$part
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
for os in linux macos windows; do
    lean --run "$checker" Proofs.QuicStreamCreditARM64Equal Expected.QuicStreamCreditARM64Baseline \
        "Quic.StreamCredit.ARM64.${os}_equal" "Quic.StreamCredit.ARM64.${os^}Expected" | sed -n '/^PASS/p'
done
leanchecker --fresh Proofs.QuicStreamCreditARM64Equal
printf 'PASS kernel replay arm64\n'

cat > Image.lean <<'LEAN'
import Models.QuicStreamCreditARM64

def main : IO Unit :=
  IO.FS.writeBinFile "image.bin" ⟨Quic.StreamCredit.ARM64.image.toArray⟩
LEAN
lean --run Image.lean
for os in linux macos windows; do
    cmp image.bin "$trusted/quic-stream-credit-images-4f59fa1/$os-arm64.bin"
    printf 'PASS linked instruction bytes %s-arm64\n' "$os"
done

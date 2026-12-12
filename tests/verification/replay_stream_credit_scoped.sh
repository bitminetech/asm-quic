#!/usr/bin/env bash
# Rebuild the independently sealed receive-credit closure and check the candidate.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_stream_credit_scoped.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR [arm64|x86_64]}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
trusted=$evidence/trusted
lane=${4:-arm64}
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
    *)
        printf 'unsupported ISA %s\n' "$lane" >&2
        exit 2
        ;;
esac
archive="$trusted/stream-credit-$lane-7caf89b/source.tar"

mkdir "$out"
cd "$out"
out=$PWD
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version
printf '%s  %s\n' "$sealed" "$archive" | sha256sum -c
tar -xf "$archive"
mkdir oleans
cp -a "$isa/$model_root" oleans/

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
    "Models/QuicStreamCredit$suffix" "Expected/QuicStreamCredit${suffix}Baseline"; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for part in Reference Arithmetic Baseline "$suffix" "${suffix}Steps" "${suffix}Guard" "${suffix}Math" "${suffix}Loads" \
    "${suffix}Memory" "${suffix}Commit" "${suffix}Stages" "${suffix}Frame" "${suffix}Run" "${suffix}Equal"; do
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
for os in linux macos windows; do
    cmp image.bin "$trusted/quic-stream-credit-images-4f59fa1/$os-$lane.bin"
    printf 'PASS linked instruction bytes %s-%s\n' "$os" "$lane"
done

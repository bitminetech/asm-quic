#!/usr/bin/env bash
# Rebuild the independently sealed expected closure before importing candidate proofs.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_crypto_unacked_arm64_scoped.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
expected="$evidence/trusted/crypto-unacked-expected-181f5c3/source.tar"

mkdir -- "$out"
cd -- "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD/oleans"
lean --version
printf '%s  %s\n' a3c607606df645077e7f9637951c5d249357b6f602265a7c1c74b49b8bd23502 "$expected" |
    sha256sum -c
tar -xf "$expected"
mkdir oleans
cp -a "$evidence/trusted/put24-arm64-f237434/oleans/Arm64" oleans/

build() {
    local module=$1 source=${2:-lean/$1.lean}
    mkdir -p "oleans/${module%/*}"
    timeout 120 lean -M 6000 -o "oleans/$module.olean" "$source"
}

eth=$(find . -path '*/EthLib/Base/ByteOrder.lean' -print -quit)
test -n "$eth"
build EthLib/Base/ByteOrder "$eth"
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicCryptoUnacked \
    Expected/QuicCryptoUnackedContract Expected/QuicCryptoUnackedLinked \
    Models/QuicCryptoUnackedARM64 Expected/QuicCryptoUnackedARM64Baseline; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for part in Geometry Words Reference Equal ARM64Fetch ARM64Steps ARM64Setup ARM64Ring \
    ARM64Frames ARM64Records ARM64Loop ARM64Result ARM64Safety ARM64Equal; do
    module="Proofs/QuicCryptoUnacked$part"
    source="lean/$module.lean"
    test ! -e "$source"
    cp "$repo/$source" "$source"
    build "$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed ARM64 expected artifacts unchanged\n'

for profile in linux macos windows; do
    timeout 120 lean --run "$repo/tests/runner/lean/CheckScoped.lean" \
        Proofs.QuicCryptoUnackedARM64Equal Expected.QuicCryptoUnackedARM64Baseline \
        "Quic.CryptoUnacked.ARM64.${profile}_equal" \
        "Quic.CryptoUnacked.ARM64.${profile^}Expected"
done
timeout 120 leanchecker --fresh Proofs.QuicCryptoUnackedARM64Equal
printf 'PASS fresh kernel replay ARM64\n'

cat > Image.lean <<'LEAN'
import Models.QuicCryptoUnackedARM64

def main : IO Unit :=
  IO.FS.writeBinFile "image.bin" ⟨Quic.CryptoUnacked.armImage.toArray⟩
LEAN
timeout 120 lean --run Image.lean
for profile in linux macos windows; do
    cmp image.bin "$evidence/trusted/quic-crypto-unacked-images-1cf7c52/$profile-arm64.bin"
    printf 'PASS exact linked instruction bytes %s-arm64\n' "$profile"
done
timeout 120 lean "$repo/tests/verification/QuicCryptoUnackedReferenceVectors.lean"
printf 'PASS reference vectors\n'
timeout 120 lean --run "$repo/tests/verification/QuicCryptoUnackedLinkedSites.lean" > linked-sites.txt
python3 "$repo/tests/verification/check_crypto_unacked_linked.py" \
    "$evidence/integration/quic-crypto-unacked-linked-1cf7c52.json" linked-sites.txt

#!/usr/bin/env bash
# Rebuild the independently sealed expected closure before importing candidate proofs.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_crypto_unacked_x86_64_scoped.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
expected="$evidence/trusted/crypto-unacked-expected-c025aa3/source.tar"

mkdir -- "$out"
cd -- "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD/oleans"
lean --version
printf '%s  %s\n' 5781995ecad1b00982ba8ad344a172557d53627e31ef271005426708ac3445ea "$expected" |
    sha256sum -c
tar -xf "$expected"
mkdir oleans
cp -a "$evidence/trusted/put24-x86-3a1ce9d/oleans/X86" oleans/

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
    Models/QuicCryptoUnackedX86_64 Expected/QuicCryptoUnackedX86_64Baseline; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for part in Geometry Words Reference Equal X86Fetch X86Steps X86Setup \
    X86Initial X86Ring X86Control X86Advance X86Offset X86FrameHead X86FrameTail X86Frames X86RecordHead \
    X86Records X86Loop X86Result X86Replay X86Safety X86Equal; do
    module="Proofs/QuicCryptoUnacked$part"
    source="lean/$module.lean"
    test ! -e "$source"
    cp "$repo/$source" "$source"
    build "$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed x86-64 expected artifacts unchanged\n'

for profile in linux macos windows; do
    timeout 120 lean --run "$repo/tests/runner/lean/CheckScoped.lean" \
        Proofs.QuicCryptoUnackedX86Equal Expected.QuicCryptoUnackedX86_64Baseline \
        "Quic.CryptoUnacked.X86_64.${profile}_equal" \
        "Quic.CryptoUnacked.X86_64.${profile^}Expected"
done
timeout 120 leanchecker --fresh Proofs.QuicCryptoUnackedX86Equal
printf 'PASS fresh kernel replay x86-64\n'

cat > Image.lean <<'LEAN'
import Models.QuicCryptoUnackedX86_64

def main : IO Unit :=
  IO.FS.writeBinFile "image.bin" ⟨Quic.CryptoUnacked.x86Image.toArray⟩
LEAN
timeout 120 lean --run Image.lean
for profile in linux macos windows; do
    cmp image.bin "$evidence/trusted/quic-crypto-unacked-images-1cf7c52/$profile-x86_64.bin"
    printf 'PASS exact linked instruction bytes %s-x86_64\n' "$profile"
done
timeout 120 lean "$repo/tests/verification/QuicCryptoUnackedReferenceVectors.lean"
printf 'PASS reference vectors\n'
timeout 120 lean --run "$repo/tests/verification/QuicCryptoUnackedLinkedSites.lean" > linked-sites.txt
python3 "$repo/tests/verification/check_crypto_unacked_linked.py" \
    "$evidence/integration/quic-crypto-unacked-linked-1cf7c52.json" linked-sites.txt

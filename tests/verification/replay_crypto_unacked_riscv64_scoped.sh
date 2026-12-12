#!/usr/bin/env bash
# Rebuild the independently sealed expected closure before importing candidate proofs.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_crypto_unacked_riscv64_scoped.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
expected="$evidence/trusted/crypto-unacked-expected-3056da7/source.tar"

mkdir -- "$out"
cd -- "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD/oleans"
lean --version
printf '%s  %s\n' 43ae487a76d04d38a8bc82d18ca12a2e015e79f4178a40977aae84cff55584c6 "$expected" |
    sha256sum -c
tar -xf "$expected"
mkdir oleans
cp -a "$evidence"/trusted/put24-riscv64-4d891dd/oleans/{LeanRV64D,Sail,Sail.olean} oleans/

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
    Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM \
    Models/QuicCryptoUnackedRISCV64 Expected/QuicCryptoUnackedRISCV64Baseline; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM; do
    source="lean/Proofs/$module.lean"
    test ! -e "$source"
    cp "$repo/$source" "$source"
    build "Proofs/$module"
done
for part in Geometry Words Reference Equal RISCV64Fetch RISCV64Steps RISCV64Memory RISCV64Scalar \
    RISCV64ALU RISCV64Access RISCV64Prefix RISCV64Ring RISCV64Advance RISCV64FrameHead \
    RISCV64Frames RISCV64Records RISCV64Replay RISCV64Safety RISCV64Equal; do
    module="Proofs/QuicCryptoUnacked$part"
    source="lean/$module.lean"
    test ! -e "$source"
    cp "$repo/$source" "$source"
    build "$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed RISCV64 expected artifacts unchanged\n'

timeout 120 lean --run "$repo/tests/runner/lean/CheckScoped.lean" \
    Proofs.QuicCryptoUnackedRISCV64Equal Expected.QuicCryptoUnackedRISCV64Baseline \
    Quic.CryptoUnacked.RISCV64.linux_equal Quic.CryptoUnacked.RISCV64.LinuxExpected
timeout 120 leanchecker --fresh Proofs.QuicCryptoUnackedRISCV64Equal
printf 'PASS fresh kernel replay RISCV64\n'

cat > Image.lean <<'LEAN'
import Models.QuicCryptoUnackedRISCV64

def main : IO Unit :=
  IO.FS.writeBinFile "image.bin" ⟨Quic.CryptoUnacked.rvImage.toArray⟩
LEAN
timeout 120 lean --run Image.lean
cmp image.bin "$evidence/trusted/quic-crypto-unacked-images-1cf7c52/linux-riscv64-fetch.bin"
head -c 148 image.bin > body.bin
cmp body.bin "$evidence/trusted/quic-crypto-unacked-images-1cf7c52/linux-riscv64.bin"
printf 'PASS exact linked instruction bytes linux-riscv64 and fetch lookahead\n'
timeout 120 lean "$repo/tests/verification/QuicCryptoUnackedReferenceVectors.lean"
printf 'PASS reference vectors\n'
timeout 120 lean --run "$repo/tests/verification/QuicCryptoUnackedLinkedSites.lean" > linked-sites.txt
python3 "$repo/tests/verification/check_crypto_unacked_linked.py" \
    "$evidence/integration/quic-crypto-unacked-linked-1cf7c52.json" linked-sites.txt

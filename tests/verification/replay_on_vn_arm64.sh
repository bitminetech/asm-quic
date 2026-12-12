#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -ne 2 ]; then
  echo 'usage: replay_on_vn_arm64.sh TRUSTED_ROOT LEAN_BIN_DIR' >&2
  exit 2
fi

trusted=$(cd "$1" && pwd)
lean_bin=$(cd "$2" && pwd)
repo=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
replay=$(mktemp -d)
trap 'rm -rf "$replay"' EXIT

export PATH="$lean_bin:$PATH"
lean --version | grep -F 'version 4.29.1'
model="$trusted/put24-arm64-f237434/oleans"
expected="$replay/expected"
eth="$replay/eth"
candidate="$replay/candidate"
mkdir -p "$replay"/{expected-source,eth-source,candidate-source} \
  "$expected"/{Expected,Proofs,Reference} "$candidate/Proofs" "$eth"

check_archive() {
  printf '%s  %s\n' "$1" "$trusted/$2/source.tar" | shasum -a 256 -c
}
check_archive 2d47b8c9ac5bb44884d3258edd427bf66f31697d2fe3c01292bd74301c0ed67e on-vn-arm64-40313f1
check_archive 656303ee116119855b4b714d777bd19be3d5e7e98edf25fd3796138406512195 on-vn-reference-8c05df7
check_archive 2c96f5b2530fa8ad4edbd82fd10970c3853226acb80ea441b34f0e387e344c3b on-vn-ethlib-c8ebfed
for archive in on-vn-arm64-40313f1 on-vn-reference-8c05df7; do
  tar xf "$trusted/$archive/source.tar" -C "$replay/expected-source"
done
tar xf "$trusted/on-vn-ethlib-c8ebfed/source.tar" -C "$replay/eth-source"

cd "$replay/eth-source"
export LEAN_PATH="$eth:$model"
for mod in Base/ByteOrder Base/Bytes Networking/Encoding/ByteReader Networking/Quic/Varint Networking/Quic/Wire Networking/Quic/Packet; do
  module="EthLib/$mod"
  mkdir -p "$eth/$(dirname "$module")"
  lean -o "$eth/$module.olean" "$module.lean"
done

cd "$replay/expected-source/lean"
export LEAN_PATH="$expected:$eth:$model"
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicOnVN Expected/QuicOnVNContract Expected/QuicOnVNARM64; do
  lean -o "$expected/$module.olean" "$module.lean"
done

cd "$replay/candidate-source"
mkdir Proofs
for module in Proofs/QuicOnVNReference Proofs/QuicOnVNARM64; do
  cp "$repo/lean/$module.lean" "$module.lean"
done
ln -s "$expected/Proofs/Baseline.olean" "$candidate/Proofs/Baseline.olean"
export LEAN_PATH="$candidate:$LEAN_PATH"
for module in Proofs/QuicOnVNReference Proofs/QuicOnVNARM64; do
  lean -o "$candidate/$module.olean" "$module.lean"
done
for pair in linux:Linux macos:Macos windows:Windows; do
  lean --run "$repo/tests/runner/lean/CheckScoped.lean" \
    Proofs.QuicOnVNARM64 Expected.QuicOnVNARM64 \
    "Quic.OnVN.ARM64.${pair%:*}_equal" "Quic.OnVN.ARM64.${pair#*:}Equal" \
    | sed -n '1p'
done
lean --run "$repo/tests/runner/lean/QuicOnVNVectors.lean"
leanchecker --fresh Proofs.QuicOnVNARM64
echo 'PASS fresh kernel replay of Proofs.QuicOnVNARM64'

cat > Image.lean <<'LEAN'
import Expected.QuicOnVNARM64

def main : IO Unit :=
  IO.FS.writeBinFile "arm-image.bin" (ByteArray.mk (Quic.OnVN.ARM64.machine .linux).image.toArray)
LEAN
lean --run Image.lean
for profile in linux-arm64 macos-arm64 windows-arm64; do
  cmp arm-image.bin "$trusted/quic-on-vn-images-c941c4b/$profile.bin"
  echo "PASS exact linked bytes $profile"
done

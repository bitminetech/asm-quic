#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -ne 3 ]; then
  echo 'usage: replay_on_vn.sh TRUSTED_ROOT LEAN_BIN_DIR {arm64|x86_64|riscv64}' >&2
  exit 2
fi

trusted=$(cd "$1" && pwd)
lean_bin=$(cd "$2" && pwd)
repo=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
replay=$(mktemp -d)
trap 'rm -rf "$replay"' EXIT

export PATH="$lean_bin:$PATH"
lean --version | grep -F 'version 4.29.1'
isa=$3
expected_support=()
candidate_support=()
profiles=(linux:Linux macos:Macos windows:Windows)
machine_arg=' .linux'
case "$isa" in
  arm64)
    model="$trusted/put24-arm64-f237434/oleans"
    seal=on-vn-aligned-arm64-d552356
    seal_sha=b9836adba5df9ded737e646a1e9becd92e015a53a21e8714c66cdf50678b67ce
    module_suffix=ARM64
    namespace_suffix=ARM64
    ;;
  x86_64)
    model="$trusted/put24-x86-3a1ce9d/oleans"
    seal=on-vn-aligned-x86-d552356
    seal_sha=83c03be4af9d61d67e4244e8b8dd0675f4dde9d8d79ef1d1df528e1ff340b4f9
    module_suffix=X86
    namespace_suffix=X86_64
    ;;
  riscv64)
    model="$trusted/put24-riscv64-4d891dd/oleans"
    seal=on-vn-aligned-riscv64-00a0ef1
    seal_sha=a7b5cfcb4acffa3a9869110f9faf37601cf81bec7303abe6c9f77aee70ff18c5
    module_suffix=RISCV64
    namespace_suffix=RISCV64
    profiles=(linux:Linux)
    machine_arg=
    expected_support=(Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM)
    candidate_support=(
      Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM
      Proofs/QuicOnVNRISCV64Decode Proofs/QuicOnVNRISCV64 Proofs/QuicOnVNRISCV64Scan
      Proofs/QuicOnVNRISCV64Setup Proofs/QuicOnVNRISCV64Run
    )
    ;;
  *)
    printf 'invalid ISA: %s\n' "$isa" >&2
    exit 2
    ;;
esac
proof=QuicOnVN$module_suffix
provider=${proof}Aligned
body_proof=$proof
if [ "$isa" = riscv64 ]; then
  body_proof=${proof}Equal
fi
namespace=Quic.OnVN.$namespace_suffix
expected="$replay/expected"
eth="$replay/eth"
candidate="$replay/candidate"
mkdir -p "$replay"/{expected-source,eth-source,candidate-source} \
  "$expected"/{Expected,Models,Proofs,Reference} "$candidate/Proofs" "$eth"

check_archive() {
  printf '%s  %s\n' "$1" "$trusted/$2/source.tar" | shasum -a 256 -c
}
check_archive "$seal_sha" "$seal"
check_archive 656303ee116119855b4b714d777bd19be3d5e7e98edf25fd3796138406512195 on-vn-reference-8c05df7
check_archive 2c96f5b2530fa8ad4edbd82fd10970c3853226acb80ea441b34f0e387e344c3b on-vn-ethlib-c8ebfed
for archive in "$seal" on-vn-reference-8c05df7; do
  tar xf "$trusted/$archive/source.tar" -C "$replay/expected-source"
done
tar xf "$trusted/on-vn-ethlib-c8ebfed/source.tar" -C "$replay/eth-source"

cd "$replay/eth-source"
export LEAN_PATH="$eth:$model"
for mod in Base/ByteOrder Base/Bytes Networking/Encoding/ByteReader Networking/Quic/Varint Networking/Quic/Wire Networking/Quic/Packet; do
  module="EthLib/$mod"
  mkdir -p "$eth/$(dirname "$module")"
  timeout 380 lean -M 6000 -o "$eth/$module.olean" "$module.lean"
done

cd "$replay/expected-source/lean"
export LEAN_PATH="$expected:$eth:$model"
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicOnVN Expected/QuicOnVNContract "${expected_support[@]}" "Expected/$proof" "Expected/$provider"; do
  timeout 380 lean -M 6000 -o "$expected/$module.olean" "$module.lean"
done

cd "$replay/candidate-source"
mkdir Proofs
for module in Proofs/QuicOnVNReference Proofs/QuicOnVNAligned "${candidate_support[@]}" "Proofs/$body_proof" "Proofs/$provider"; do
  cp "$repo/lean/$module.lean" "$module.lean"
done
ln -s "$expected/Proofs/Baseline.olean" "$candidate/Proofs/Baseline.olean"
export LEAN_PATH="$candidate:$LEAN_PATH"
for module in Proofs/QuicOnVNReference Proofs/QuicOnVNAligned "${candidate_support[@]}" "Proofs/$body_proof" "Proofs/$provider"; do
  timeout 380 lean -M 6000 -o "$candidate/$module.olean" "$module.lean"
done
for pair in "${profiles[@]}"; do
  lean --run "$repo/tests/runner/lean/CheckScoped.lean" \
    "Proofs.$provider" "Expected.$provider" \
    "$namespace.${pair%:*}_aligned_equal" "$namespace.${pair#*:}AlignedEqual" \
    | sed -n '1p'
done
(
  # The pinned decoder recursively traverses large version lists.
  ulimit -s 65536
  timeout 85 lean -M 6000 --tstack=65536 --run "$repo/tests/runner/lean/QuicOnVNVectors.lean"
)
timeout 380 leanchecker --fresh "Proofs.$provider"
echo "PASS fresh kernel replay of Proofs.$provider"

cat > Image.lean <<LEAN
import Expected.$provider

def main : IO Unit :=
  IO.FS.writeBinFile "image.bin" (ByteArray.mk ($namespace.alignedMachine$machine_arg).image.toArray)
LEAN
lean --run Image.lean
for pair in "${profiles[@]}"; do
  profile=${pair%:*}-$isa
  linked_image=$profile
  if [ "$isa" = riscv64 ]; then
    linked_image=$profile-fetch
  fi
  cmp image.bin "$trusted/quic-on-vn-images-3e5ab10/$linked_image.bin"
  echo "PASS exact linked bytes $profile"
done

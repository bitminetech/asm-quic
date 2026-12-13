#!/usr/bin/env bash
# Replay the reference, exact linked images, and seven machine proofs.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_stream_read_components.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
expected="$evidence/trusted/stream-read-expected-a675a9f/source.tar"
reference="$evidence/trusted/stream-read-reference-39efc8c/source.tar"
ethlib="$evidence/trusted/assign-ids-ethlib-c8ebfed/source.tar"
audit="$evidence/integration/quic-stream-read-linked-0a73adf.json"
images="$evidence/trusted/quic-stream-read-images-0a73adf"

mkdir -- "$out"
cd -- "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD/oleans"
lean --version
printf '%s  %s\n' \
  d9c6f9ae43f1a067d5243280f75bd86b4cac82d7c74deaabf34b3cbd4829086e "$expected" \
  a3ec4b06e3703929ecfe73d05345194e314c5e744200d4e0f816e5c848e1b692 "$reference" \
  e6f0224156e6f9f189655b6baca9b71db58e4f9bd7d97e93ffa27c9a83252629 "$ethlib" \
  38266e9897f17b3fe74caea4255ef813aba4b9369550ac5be0f40790cd68a70e "$audit" |
    sha256sum -c
tar -xf "$expected"
for source in lean/Reference/QuicStreamRead.lean docs/reference/packets.md include/state.inc; do
  tar -xOf "$reference" "$source" | cmp - "$source"
done
tar -xf "$ethlib"
mkdir oleans
ln -s "$evidence/trusted/put24-arm64-f237434/oleans/Arm64" oleans/Arm64
ln -s "$evidence/trusted/put24-x86-3a1ce9d/oleans/X86" oleans/X86
for dependency in "$evidence/trusted/put24-riscv64-4d891dd/oleans/"*; do
  case "${dependency##*/}" in
    LeanRV64D*|Sail*) ln -s "$dependency" "oleans/${dependency##*/}" ;;
  esac
done

build() {
  local module=$1 source=${2:-lean/$1.lean}
  mkdir -p "oleans/${module%/*}"
  timeout 180 lean -M 6000 -o "oleans/$module.olean" "$source"
}

for module in EthLib/Base/{Bytes,ByteOrder} EthLib/Networking/Encoding/ByteReader \
    EthLib/Networking/Quic/{Varint,Wire,Packet,Frame}; do
  build "$module" "$module.lean"
done
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicStreamRead \
    Expected/QuicStreamRead{Contract,ARM64,X86_64} Models/RISCV64{LinuxRAM,StableRAM} \
    Expected/QuicStreamReadRISCV64; do
  build "$module"
done
find oleans -type f -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for part in Reference Geometry Traversal ARM64Fetch ARM64Steps ARM64Memory ARM64Branches ARM64Byte ARM64Copy \
    ARM64Capacity ARM64Setup ARM64Chunk ARM64Select ARM64State ARM64Entry ARM64Arithmetic ARM64Cursor \
    ARM64Loans ARM64ChunkCopy ARM64Events ARM64TraceSpec ARM64EntryTrace \
    ARM64LoopStep ARM64Loop ARM64Run ARM64Equal X86Fetch X86Steps X86Capacity X86Setup X86Return X86Header X86Copy X86Select X86Frame X86CopyRange X86Cursor X86LoopStep X86TraceSpec X86Loop X86Entry X86Run X86Safety X86Equal; do
  module="Proofs/QuicStreamRead$part"
  test ! -e "lean/$module.lean"
  cp "$repo/lean/$module.lean" "lean/$module.lean"
  build "$module"
done
for module in Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM \
    Proofs/QuicStreamReadRVFetch Proofs/QuicStreamReadRVSteps Proofs/QuicStreamReadRVMemory \
    Proofs/QuicStreamReadRVScalar Proofs/QuicStreamReadRVInstructions Proofs/QuicStreamReadRVPaths \
    Proofs/QuicStreamReadRVCapacity Proofs/QuicStreamReadRVSetup Proofs/QuicStreamReadRVHeader \
    Proofs/QuicStreamReadRVByte Proofs/QuicStreamReadRVSelect Proofs/QuicStreamReadRVCopyRange \
    Proofs/QuicStreamReadRVChunk Proofs/QuicStreamReadRVLoop \
    Proofs/QuicStreamReadRVEntry Proofs/QuicStreamReadRVRun Proofs/QuicStreamReadRVPublic \
    Proofs/QuicStreamReadRVSafety Proofs/QuicStreamReadRVBound Proofs/QuicStreamReadRVEqual; do
  test ! -e "lean/$module.lean"
  cp "$repo/lean/$module.lean" "lean/$module.lean"
  build "$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null

timeout 180 lean -M 6000 "$repo/tests/verification/QuicStreamReadReferenceVectors.lean"
timeout 180 lean -M 6000 --run "$repo/tests/verification/QuicStreamReadLinkedBytes.lean" > linked-sites.txt
for profile in linux macos windows; do
  cmp stream-read-arm64.bin "$images/$profile-arm64.bin"
  cmp stream-read-x86_64.bin "$images/$profile-x86_64.bin"
done
cmp stream-read-riscv64.bin "$images/linux-riscv64.bin"
cmp stream-read-riscv64-fetch.bin "$images/linux-riscv64-fetch.bin"
python3 "$repo/tests/verification/check_stream_read_linked.py" "$audit" linked-sites.txt

for module in Proofs.QuicStreamReadARM64Equal Proofs.QuicStreamReadTraversal \
    Proofs.QuicStreamReadX86Setup Proofs.QuicStreamReadX86Return \
    Proofs.QuicStreamReadX86Equal Proofs.QuicStreamReadRVEqual; do
  timeout 180 leanchecker --fresh "$module"
done

for os in linux macos windows; do
  case "$os" in
    linux) expected_name=LinuxExpected ;;
    macos) expected_name=MacosExpected ;;
    windows) expected_name=WindowsExpected ;;
  esac
  for arch in ARM64 X86_64; do
    case "$arch" in
      ARM64) proof=ARM64 ;;
      X86_64) proof=X86 ;;
    esac
    timeout 180 lean -M 6000 --run "$repo/tests/runner/lean/CheckScoped.lean" \
      "Proofs.QuicStreamRead${proof}Equal" "Expected.QuicStreamRead$arch" \
      "Quic.StreamRead.$arch.${os}_equal" "Quic.StreamRead.$arch.$expected_name" \
      > "scoped-$os-$arch.log"
    head -1 "scoped-$os-$arch.log"
  done
done

timeout 180 lean -M 6000 --run "$repo/tests/runner/lean/CheckScoped.lean" \
  Proofs.QuicStreamReadRVEqual Expected.QuicStreamReadRISCV64 \
  Quic.StreamRead.RISCV64.linux_equal Quic.StreamRead.RISCV64.LinuxExpected \
  > scoped-linux-RISCV64.log
head -1 scoped-linux-RISCV64.log

#!/usr/bin/env bash
# Development replay of the RISC-V linked image, fetched call and byte result.
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(cd -- "$1" && pwd)
lean_bin=$(cd -- "$2" && pwd)
export PATH="$lean_bin:/usr/bin:/bin"
fresh=$(mktemp -d "${TMPDIR:-/tmp}/range-remove-rv64.XXXXXXXX")
printf 'Replay directory %s\n' "$fresh"
closure="$trusted/range-remove-rv-trace-d4a8167/source.tar"
printf '%s  %s\n' \
  caf8cd12bcf13129d11610247509b51cfaa38aee6b2fefad2532be95957f198f "$closure" \
  543b04c9aac2320e47e966c0cfde930369f5a74d2f123aaf40b5b76aa919ce25 "$trusted/range-remove-images-702a758/riscv64.bin" | sha256sum -c
tar -xf "$closure" -C "$fresh"
mkdir -p "$fresh"/oleans/{Reference,Expected,Models,Proofs} "$fresh/lean/Proofs"
cp "$repo"/lean/Proofs/{RISCV64LinuxRAM,RISCV64StableRAM,RISCV64WordRAM,QuicRangeRemoveReference}.lean "$fresh/lean/Proofs/"
cp "$repo"/lean/Proofs/QuicRangeRemoveRISCV64{Decode,Fetch,Read,Write,Scalar,Iteration,Call,Bytes}.lean "$fresh/lean/Proofs/"
export LEAN_PATH="$fresh/oleans:$trusted/put24-riscv64-4d891dd/oleans"
cd "$fresh/lean"
for mod in Reference/QuicRangeRemove Expected/QuicRangeRemoveContract \
    Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM Models/QuicRangeRemoveRISCV64 \
    Expected/QuicRangeRemoveRISCV64{Decode,Fetch,Read,Write,Scalar,Iteration,Call,Bytes,Trace} \
    Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM Proofs/QuicRangeRemoveReference \
    Proofs/QuicRangeRemoveRISCV64{Decode,Fetch,Read,Write,Scalar,Iteration,Call,Bytes}; do
  "$lean_bin/lean" --trust=0 -s 262144 -o "$fresh/oleans/$mod.olean" "$mod.lean"
done
checker="$repo/tests/runner/lean/CheckScoped.lean"
audit() {
  "$lean_bin/lean" --trust=0 --run "$checker" "Proofs.QuicRangeRemoveRISCV64$1" \
    "Expected.QuicRangeRemoveRISCV64$1" "Quic.RangeRemove.RISCV64.$2" "Quic.RangeRemove.RISCV64.$3" |
    sed -n '/^PASS /p'
}
audit Decode image_partition ImagePartitionExpected
audit Decode fetch_extent FetchExtentExpected
audit Decode decode_image DecodeExpected
audit Fetch fetch_decode FetchDecodeExpected
audit Read read ReadExpected
audit Write write WriteExpected
audit Scalar scalar ScalarExpected
audit Iteration iteration IterationExpected
audit Call entry EntryExpected
audit Call exit ExitExpected
audit Call call CallExpected
audit Bytes byte_bridge BytesExpected
audit_trace() {
  "$lean_bin/lean" --trust=0 --run "$checker" "Proofs.QuicRangeRemoveRISCV64$1" \
    Expected.QuicRangeRemoveRISCV64Trace "Quic.RangeRemove.RISCV64.$2" "Quic.RangeRemove.RISCV64.$3" |
    sed -n '/^PASS /p'
}
audit_trace Iteration iteration_traced IterationTraceExpected
audit_trace Call entry_traced EntryTraceExpected
audit_trace Call exit_traced ExitTraceExpected
audit_trace Call call_traced CallTraceExpected
audit_trace Call observed_trace ObservedTraceExpected
"$lean_bin/lean" --trust=0 --run "$checker" Proofs.QuicRangeRemoveReference Expected.QuicRangeRemoveContract \
  Quic.RangeRemove.loop_refines_reference Quic.RangeRemove.LoopExpected | sed -n '/^PASS /p'
"$lean_bin/leanchecker" Proofs.QuicRangeRemoveReference
for proof in Decode Fetch Read Write Scalar Iteration Call Bytes; do
  "$lean_bin/leanchecker" "Proofs.QuicRangeRemoveRISCV64$proof"
done
cat > Image.lean <<'LEAN'
import Models.QuicRangeRemoveRISCV64
#eval IO.FS.writeBinFile "riscv64.bin"
  ⟨(Quic.RangeRemove.RISCV64.imageBytes.map UInt8.ofBitVec).toArray⟩
LEAN
"$lean_bin/lean" --trust=0 Image.lean
cmp riscv64.bin "$trusted/range-remove-images-702a758/riscv64.bin"
printf 'PASS RISC-V Lean image matches frozen linked leaf bytes\n'

source "$repo/tests/verification/range_remove_registration.sh"
range_remove_registration riscv64 RISCV64 RISCV64

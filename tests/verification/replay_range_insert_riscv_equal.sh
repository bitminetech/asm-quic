#!/usr/bin/env bash
# Replay the complete RISC-V Linux proof against separately sealed expected sources.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(realpath -- "$1")
bin=$(realpath -- "$2")
artifact_root=$(realpath -- "$3")
objdump=$(realpath -- "$4")
export PATH="$bin:/usr/bin:/bin"
out=$(mktemp -d "$(realpath -- "$5")/riscv64-equal.XXXXXXXX")
printf 'Replay directory %s\n' "$out"

while read -r digest seal; do
  path=$trusted/$seal/source.tar
  printf '%s  %s\n' "$digest" "$path" | sha256sum -c
  tar xf "$path" -C "$out"
done <<'SEALS'
dcad924dbcdbd378c7a2d5946602b866382e66a7d8d0629758e872318a9f526a put24-baseline-expected-c99e891
4b01bd9b4c8a903aacfa61bba822887ad5649755248138ddfcf23b137182e084 range-insert-reference-expected-e153d31
dc77086f1e06d4e02b8528194489b49b04d3e447241e20a003592fea6c03e788 range-insert-rv-x86-decode-expected-ee48952
db2a4e1bc37cbc91ed095f31230c302d208b472e648d6fbc554383af675e6a6e range-insert-rv-fetch-expected-84e527c
29ea320570b075038f2ba0cbc204eee8f577745534a7cfa7400a846edb7a979a range-insert-rv-memory-scalar-expected-b1170ce
dfde0c6dcd40bb47f7d40583df4caeab50b6bb40a5b5f5087542381adbc90f9a range-insert-rv-iteration-expected-c8a2bbf
6e614b2abf83907f515fa9f21d931ba853102397428b7d465968a10f4419fdac range-insert-rv-entry-exit-expected-bf10eb6
ddbad3aa9d3c1671a548eb0d1f7c21df9f8c82cd1de089dede56ff113de9a9dc range-insert-rv-call-expected-ddeea18
1816a1b7586d379dc98b724abcd42afc5255b6076f9525609c6a77dd52e0ac32 range-insert-rv-baseline-expected-db3518e
SEALS

mkdir -p "$out/oleans/"{Models,Expected,Proofs,Reference}
cp "$root/lean/Proofs/QuicPut24Contract.lean" "$out/lean/Proofs/"
cp "$root/lean/Proofs/QuicRangeInsert"{Reference,RISCV64Decode,RISCV64Fetch,RISCV64Read,RISCV64Write,RISCV64Scalar,RISCV64Iteration,RISCV64Entry,RISCV64Exit,RISCV64Call,RISCV64Bytes,RISCV64Baseline}.lean "$out/lean/Proofs/"
cp "$root/lean/Models/RISCV64WordRAM.lean" "$out/lean/Models/"
cp "$root/lean/Proofs/RISCV64"{LinuxRAM,StableRAM,WordRAM}.lean "$out/lean/Proofs/"
export LEAN_PATH="$out/oleans:$trusted/put24-riscv64-4d891dd/oleans"
cd "$out/lean"
for module in Proofs/Baseline Expected/QuicPut24Contract Proofs/QuicPut24Contract \
    Reference/QuicRangeInsert Expected/QuicRangeInsertContract Proofs/QuicRangeInsertReference \
    Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM \
    Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM \
    Models/QuicRangeInsertRISCV64 \
    Expected/QuicRangeInsertRISCV64Decode Proofs/QuicRangeInsertRISCV64Decode \
    Expected/QuicRangeInsertRISCV64Fetch Proofs/QuicRangeInsertRISCV64Fetch \
    Expected/QuicRangeInsertRISCV64Read Proofs/QuicRangeInsertRISCV64Read \
    Expected/QuicRangeInsertRISCV64Write Proofs/QuicRangeInsertRISCV64Write \
    Expected/QuicRangeInsertRISCV64Scalar Proofs/QuicRangeInsertRISCV64Scalar \
    Expected/QuicRangeInsertRISCV64Iteration Proofs/QuicRangeInsertRISCV64Iteration \
    Expected/QuicRangeInsertRISCV64Entry Proofs/QuicRangeInsertRISCV64Entry \
    Expected/QuicRangeInsertRISCV64Exit Proofs/QuicRangeInsertRISCV64Exit \
    Expected/QuicRangeInsertRISCV64Call Proofs/QuicRangeInsertRISCV64Call \
    Proofs/QuicRangeInsertRISCV64Bytes \
    Expected/QuicRangeInsertRISCV64Baseline Proofs/QuicRangeInsertRISCV64Baseline; do
  "$bin/lean" --trust=0 -s 262144 -o "$out/oleans/$module.olean" "$module.lean"
done

while read -r scope exp theorem statement; do
  "$bin/lean" --trust=0 --run "$root/tests/runner/lean/CheckScoped.lean" \
    "Proofs.QuicRangeInsertRISCV64$scope" "Expected.QuicRangeInsertRISCV64$exp" \
    "Quic.RangeInsert.RISCV64.$theorem" "Quic.RangeInsert.RISCV64.$statement" |
    sed -n '/^PASS /p'
done <<'CLAIMS'
Iteration Iteration iteration IterationExpected
Entry Entry entry EntryExpected
Exit Exit exit ExitExpected
Call Call call CallExpected
Bytes Call byte_bridge BytesExpected
Baseline Baseline linux_equal LinuxExpected
CLAIMS
"$bin/leanchecker" --fresh Proofs.QuicRangeInsertRISCV64Baseline
printf 'PASS fresh RISC-V Linux kernel replay\n'

cat > Artifact.lean <<'LEAN'
import Expected.QuicRangeInsertRISCV64Baseline
open Quic.RangeInsert.RISCV64
#eval IO.FS.writeBinFile "leaf.bin" ⟨(imageBytes.map UInt8.ofBitVec).toArray⟩
#eval IO.FS.writeBinFile "caller.bin" ⟨callerSuffix.toArray⟩
#eval IO.FS.writeFile "entries.txt" (toString linkedEntry.toNat)
LEAN
"$bin/lean" --trust=0 Artifact.lean
cmp leaf.bin "$trusted/range-insert-images-8fe8dbe/riscv64.bin"
python3 -B -E "$root/tests/verification/check_range_insert_linked.py" "$artifact_root" \
  "$trusted/artifacts-8fe8dbe/runners.json" "$trusted/range-insert-images-8fe8dbe" "$objdump" > "$out/linked.json"
python3 - "$out/linked.json" <<'PY'
import json
from pathlib import Path
import sys

report = json.loads(Path(sys.argv[1]).read_text())
caller = Path("caller.bin").read_bytes()
entries = list(map(int, Path("entries.txt").read_text().splitlines()))
for target, entry in zip(("linux-riscv64",), entries, strict=True):
    observed = report[target]
    assert int(observed["entry"], 16) == entry, target
    edge, = observed["calls"]
    assert edge["displacement"] == 40 and int(edge["continuation"], 16) == int(edge["site"], 16) + 4, target
    assert caller == bytes.fromhex(edge["setup_bytes"] + edge["bytes"] + edge["continuation_bytes"]), target
    print(f"PASS linked Lean leaf, caller suffix, and return for {target}")
PY

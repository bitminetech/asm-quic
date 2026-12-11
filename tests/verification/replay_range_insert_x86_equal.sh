#!/usr/bin/env bash
# Replay the complete x86-64 proofs against separately sealed expected sources.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(realpath -- "$1")
bin=$(realpath -- "$2")
artifact_root=$(realpath -- "$3")
objdump=$(realpath -- "$4")
export PATH="$bin:/usr/bin:/bin"
out=$(mktemp -d "$(realpath -- "$5")/x86_64-equal.XXXXXXXX")
printf 'Replay directory %s\n' "$out"

while read -r digest seal; do
  path=$trusted/$seal/source.tar
  printf '%s  %s\n' "$digest" "$path" | sha256sum -c
  tar xf "$path" -C "$out"
done <<'SEALS'
dcad924dbcdbd378c7a2d5946602b866382e66a7d8d0629758e872318a9f526a put24-baseline-expected-c99e891
4b01bd9b4c8a903aacfa61bba822887ad5649755248138ddfcf23b137182e084 range-insert-reference-expected-e153d31
dc77086f1e06d4e02b8528194489b49b04d3e447241e20a003592fea6c03e788 range-insert-rv-x86-decode-expected-ee48952
8695bd4edac8a5336ceb0440520f906abb93a9ed11a3887bf351960ec42d5f3b range-insert-x86-iteration-expected-7ae9e78
f43aa01c2a78f78302b2357a1bbada4dcecff321a3f663ad03a233510b64aab6 range-insert-x86-entry-expected-a8f6842
01ae83de9bb2afd940179c60c04045a204765514b3830a8a1388d1e8e53276ce range-insert-x86-exit-expected-07d146b
075432f6ece91477ddb27a0bf8fb9f6074f4441f90ebf0c45ffc85fcdfa5da92 range-insert-x86-call-expected-93867d2
bab47fd6d2afceafb6d422b532c24e6c1deb83d63c27fdc8a11812ed1b419976 range-insert-x86-baseline-expected-562a2f6
SEALS

mkdir -p "$out/oleans/"{Models,Expected,Proofs,Reference}
cp "$root/lean/Proofs/QuicPut24Contract.lean" "$out/lean/Proofs/"
cp "$root/lean/Proofs/QuicRangeInsert"{Reference,X86Decode,X86Iteration,X86Entry,X86Exit,X86Call,X86Bytes,X86Baseline}.lean "$out/lean/Proofs/"
export LEAN_PATH="$out/oleans:$trusted/put24-x86-3a1ce9d/oleans"
cd "$out/lean"
for module in Proofs/Baseline Expected/QuicPut24Contract Proofs/QuicPut24Contract \
    Reference/QuicRangeInsert Expected/QuicRangeInsertContract Proofs/QuicRangeInsertReference \
    Models/QuicRangeInsertX86_64 Expected/QuicRangeInsertX86Decode Proofs/QuicRangeInsertX86Decode \
    Expected/QuicRangeInsertX86Iteration Proofs/QuicRangeInsertX86Iteration \
    Expected/QuicRangeInsertX86Entry Proofs/QuicRangeInsertX86Entry \
    Expected/QuicRangeInsertX86Exit Proofs/QuicRangeInsertX86Exit \
    Expected/QuicRangeInsertX86Call Proofs/QuicRangeInsertX86Call \
    Proofs/QuicRangeInsertX86Bytes \
    Expected/QuicRangeInsertX86Baseline Proofs/QuicRangeInsertX86Baseline; do
  "$bin/lean" --trust=0 -s 262144 -o "$out/oleans/$module.olean" "$module.lean"
done

while read -r scope exp theorem statement; do
  "$bin/lean" --trust=0 --run "$root/tests/runner/lean/CheckScoped.lean" \
    "Proofs.QuicRangeInsertX86$scope" "Expected.QuicRangeInsertX86$exp" \
    "Quic.RangeInsert.X86_64.$theorem" "Quic.RangeInsert.X86_64.$statement" |
    sed -n '/^PASS /p'
done <<'CLAIMS'
Iteration Iteration iteration_traced IterationExpected
Entry Entry entry_traced EntryExpected
Exit Exit exit_traced ExitExpected
Call Call call CallExpected
Bytes Call byte_bridge BytesExpected
Baseline Baseline linux_equal LinuxExpected
Baseline Baseline windows_equal WindowsExpected
Baseline Baseline macos_equal MacosExpected
CLAIMS
"$bin/leanchecker" --fresh Proofs.QuicRangeInsertX86Baseline
printf 'PASS fresh x86-64 kernel replay\n'

cat > Artifact.lean <<'LEAN'
import Expected.QuicRangeInsertX86Baseline
open Quic.RangeInsert.X86_64
#eval IO.FS.writeBinFile "leaf.bin" ⟨image.toArray⟩
#eval IO.FS.writeBinFile "caller.bin" ⟨callerSuffix.toArray⟩
#eval IO.FS.writeFile "entries.txt" (String.intercalate "\n"
  ([OS.linux, .windows, .macos].map (fun os => toString (linkedEntry os).toNat)))
LEAN
"$bin/lean" --trust=0 Artifact.lean
cmp leaf.bin "$trusted/range-insert-images-8fe8dbe/x86_64.bin"
python3 -B -E "$root/tests/verification/check_range_insert_linked.py" "$artifact_root" \
  "$trusted/artifacts-8fe8dbe/runners.json" "$trusted/range-insert-images-8fe8dbe" "$objdump" > "$out/linked.json"
python3 - "$out/linked.json" <<'PY'
import json
from pathlib import Path
import sys

report = json.loads(Path(sys.argv[1]).read_text())
caller = Path("caller.bin").read_bytes()
entries = list(map(int, Path("entries.txt").read_text().splitlines()))
for target, entry in zip(("linux-x86_64", "windows-x86_64", "macos-x86_64"), entries, strict=True):
    observed = report[target]
    assert int(observed["entry"], 16) == entry, target
    edge, = observed["calls"]
    assert edge["displacement"] == 29 and int(edge["continuation"], 16) == int(edge["site"], 16) + 5, target
    assert caller == bytes.fromhex(edge["setup_bytes"] + edge["bytes"] + edge["continuation_bytes"]), target
    print(f"PASS linked Lean leaf, caller suffix, and return for {target}")
PY

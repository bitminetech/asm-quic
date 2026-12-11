#!/usr/bin/env bash
# Replay the complete ARM64 proofs against separately sealed expected sources.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(realpath -- "$1")
bin=$(realpath -- "$2")
artifact_root=$(realpath -- "$3")
objdump=$(realpath -- "$4")
export PATH="$bin:/usr/bin:/bin"
out=$(mktemp -d "$(realpath -- "$5")/arm64-equal.XXXXXXXX")
printf 'Replay directory %s\n' "$out"

while read -r digest seal; do
  path=$trusted/$seal/source.tar
  printf '%s  %s\n' "$digest" "$path" | sha256sum -c
  tar xf "$path" -C "$out"
done <<'SEALS'
dcad924dbcdbd378c7a2d5946602b866382e66a7d8d0629758e872318a9f526a put24-baseline-expected-c99e891
4b01bd9b4c8a903aacfa61bba822887ad5649755248138ddfcf23b137182e084 range-insert-reference-expected-e153d31
0538368181f8c685cb7603aeb4bab180879aec97a9128e308d6054ac4aa83d7f range-insert-arm64-decode-expected-3d43f02
ef119ff17da55c2167900c646cd4044ecdbd6ff247f6b9aeb3142e8b2b0d1852 range-insert-arm64-iteration-expected-fa25ff9
b10a265ba96183acf19787537d439bf716b38ebae1455c83ff12f60b07f9b4c8 range-insert-arm64-exit-expected-f2d2ceb
8e8c0ed78965c328c6b5a1245de36a8836acdf098e469892b4c0e4daa571f195 range-insert-arm64-entry-expected-9095547
009b76529a8efda2a92ccafd61beb86b8344e8ac1b8abd0e1fb31353d79e8399 range-insert-arm64-call-expected-bd4e48b
38040107072391aa3111fd4dbb36e7c181bfe938bb607909303322da58e933ea range-insert-arm64-bytes-expected-ace1b0b
785dbbcc0990524d24ec384d3266e67370bdf711c74613ebd62cefb9aa1bb03c range-insert-arm64-baseline-expected-1826941
SEALS

mkdir -p "$out/oleans/"{Models,Expected,Proofs,Reference}
cp "$root/lean/Proofs/QuicPut24Contract.lean" "$out/lean/Proofs/"
cp "$root/lean/Proofs/QuicRangeInsert"{Reference,ARM64Decode,ARM64Iteration,ARM64Entry,ARM64Exit,ARM64Call,ARM64Bytes,ARM64Baseline}.lean "$out/lean/Proofs/"
export LEAN_PATH="$out/oleans:$trusted/put24-arm64-f237434/oleans"
cd "$out/lean"
for module in Proofs/Baseline Expected/QuicPut24Contract Proofs/QuicPut24Contract \
    Reference/QuicRangeInsert Expected/QuicRangeInsertContract Proofs/QuicRangeInsertReference \
    Models/QuicRangeInsertARM64 Expected/QuicRangeInsertARM64Decode Proofs/QuicRangeInsertARM64Decode \
    Expected/QuicRangeInsertARM64Iteration Proofs/QuicRangeInsertARM64Iteration \
    Expected/QuicRangeInsertARM64Exit Proofs/QuicRangeInsertARM64Exit \
    Expected/QuicRangeInsertARM64Entry Proofs/QuicRangeInsertARM64Entry \
    Expected/QuicRangeInsertARM64Call Proofs/QuicRangeInsertARM64Call \
    Expected/QuicRangeInsertARM64Bytes Proofs/QuicRangeInsertARM64Bytes \
    Expected/QuicRangeInsertARM64Baseline Proofs/QuicRangeInsertARM64Baseline; do
  "$bin/lean" --trust=0 -s 262144 -o "$out/oleans/$module.olean" "$module.lean"
done

while read -r scope theorem statement; do
  "$bin/lean" --trust=0 --run "$root/tests/runner/lean/CheckScoped.lean" \
    "Proofs.QuicRangeInsertARM64$scope" "Expected.QuicRangeInsertARM64$scope" \
    "Quic.RangeInsert.ARM64.$theorem" "Quic.RangeInsert.ARM64.$statement" |
    sed -n '/^PASS /p'
done <<'CLAIMS'
Call call CallExpected
Bytes byte_bridge BytesExpected
Baseline linux_equal LinuxExpected
Baseline windows_equal WindowsExpected
Baseline macos_equal MacosExpected
CLAIMS
"$bin/leanchecker" --fresh Proofs.QuicRangeInsertARM64Baseline
printf 'PASS fresh ARM64 kernel replay\n'

cat > Artifact.lean <<'LEAN'
import Expected.QuicRangeInsertARM64Baseline
open Quic.RangeInsert.ARM64
#eval IO.FS.writeBinFile "leaf.bin" ⟨((words.flatMap Arm64.Program.wordToBytesLE).map UInt8.ofBitVec).toArray⟩
#eval IO.FS.writeBinFile "caller.bin" ⟨callerSuffix.toArray⟩
#eval IO.FS.writeFile "entries.txt" (String.intercalate "\n"
  ([OS.linux, .windows, .macos].map (fun os => toString (linkedEntry os).toNat)))
LEAN
"$bin/lean" --trust=0 Artifact.lean
cmp leaf.bin "$trusted/range-insert-images-8fe8dbe/arm64.bin"
python3 -B -E "$root/tests/verification/check_range_insert_linked.py" "$artifact_root" \
  "$trusted/artifacts-8fe8dbe/runners.json" "$trusted/range-insert-images-8fe8dbe" "$objdump" > "$out/linked.json"
python3 - "$out/linked.json" <<'PY'
import json
from pathlib import Path
import sys

report = json.loads(Path(sys.argv[1]).read_text())
caller = Path("caller.bin").read_bytes()
entries = list(map(int, Path("entries.txt").read_text().splitlines()))
for target, entry in zip(("linux-arm64", "windows-arm64", "macos-arm64"), entries, strict=True):
    observed = report[target]
    assert int(observed["entry"], 16) == entry, target
    edge, = observed["calls"]
    assert edge["displacement"] == 48 and int(edge["continuation"], 16) == int(edge["site"], 16) + 4, target
    assert caller == bytes.fromhex(edge["setup_bytes"] + edge["bytes"] + edge["continuation_bytes"]), target
    print(f"PASS linked Lean leaf, caller suffix, and return for {target}")
PY

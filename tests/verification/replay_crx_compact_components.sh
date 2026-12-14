#!/usr/bin/env bash
# Rebuild the sealed CRYPTO compaction statements and check their completed proofs.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_crx_compact_components.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
trusted=$evidence/trusted
expected=$trusted/crx-compact-expected-7c1737b/source.tar
rv_expected=$trusted/crx-compact-rv-505e7d0/source.tar
reference=$trusted/crx-compact-reference-b46e0e6/source.tar
manifest=$trusted/artifacts-16382f3/runners.json
linked=$evidence/integration/quic-crx-compact-linked-16382f3.json

mkdir -- "$out"
cd -- "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD/oleans"
lean --version
printf '%s  %s\n' \
    6f2a5f359dc316c76a4b72fb92e90da88451827501e3b16928a50e4bf090d7ce "$expected" \
    1e6c76e0ef932b738afbb1e7c30934bf3d9586494d57f348d21ff2ebb504506c "$rv_expected" \
    75af53d8b4e304fff69e7828361feedbaba48a48f5426a5795202190b3f2f595 "$reference" \
    d16208fc86cd9d64d885cddde70dbda3f12d1cead101abea156fea7cda65ef7c "$manifest" \
    ea4180ce898b90f4662d49904a62bf1767cb27bbcecc01f73011043188fa3123 "$linked" | sha256sum -c
tar -xf "$expected"
mkdir reference rv-expected oleans
tar -xf "$reference" -C reference
tar -xf "$rv_expected" -C rv-expected
rv_source=lean/Expected/QuicCrxCompactRISCV64.lean
find rv-expected -type f | LC_ALL=C sort | while IFS= read -r file; do
    original=${file#rv-expected/}
    if [[ "$original" != "$rv_source" ]]; then
        cmp "$file" "$original"
    fi
done
cmp "rv-expected/$rv_source" "$repo/$rv_source"
cp "rv-expected/$rv_source" "$rv_source"
for file in lean/Reference/QuicCrxCompact.lean lean/Expected/QuicCrxCompactContract.lean; do
    cmp "$file" "reference/$file"
done
cp -a "$trusted/put24-arm64-f237434/oleans/Arm64" oleans/
cp -a "$trusted/put24-x86-3a1ce9d/oleans/X86" oleans/
rv=$trusted/put24-riscv64-4d891dd/oleans
cp -a "$rv/LeanRV64D" "$rv/Sail" "$rv/Sail.olean" oleans/

build() {
    local module=$1
    mkdir -p "oleans/${module%/*}"
    timeout 900 lean -M 6000 -s 262144 -o "oleans/$module.olean" "lean/$module.lean"
}

for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicCrxCompact \
    Expected/QuicCrxCompactContract Expected/QuicCrxCompactBaseline Expected/QuicCrxCompactLinked \
    Expected/QuicCrxCompactARM64 Expected/QuicCrxCompactX86_64 Models/RISCV64LinuxRAM \
    Models/RISCV64StableRAM Models/RISCV64WordRAM Expected/QuicCrxCompactRISCV64; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

build_proofs() {
    local name module source
    for name in "$@"; do
        module=Proofs/$name
        source=lean/$module.lean
        test ! -e "$source"
        cp "$repo/$source" "$source"
        build "$module"
    done
}

# Each lane imports only the sealed roots, shared lemmas and its own ISA.
build_proofs RISCV64LinuxRAM RISCV64StableRAM \
    RISCV64WordRAM QuicCrxCompactReference \
    QuicCrxCompactGeometry QuicCrxCompactSlotView \
    QuicCrxCompactMemoryAlgebra QuicCrxCompactPositive \
    QuicCrxCompactTable QuicCrxCompactFormat
pids=()
build_proofs QuicCrxCompactARM64Fetch QuicCrxCompactARM64Memory \
    QuicCrxCompactARM64Count QuicCrxCompactARM64Copy \
    QuicCrxCompactARM64Publish QuicCrxCompactARM64Return \
    QuicCrxCompactARM64Ranges QuicCrxCompactARM64Retire \
    QuicCrxCompactARM64ValidateTail QuicCrxCompactARM64ValidateHead \
    QuicCrxCompactARM64Empty QuicCrxCompactARM64Frame \
    QuicCrxCompactARM64Scan QuicCrxCompactARM64ScanLoop \
    QuicCrxCompactARM64ScanReference QuicCrxCompactARM64Guard \
    QuicCrxCompactARM64Validation QuicCrxCompactARM64ShiftLoop \
    QuicCrxCompactARM64SlideLoop QuicCrxCompactARM64SlotMemory \
    QuicCrxCompactARM64ShiftRanges QuicCrxCompactARM64RetireRanges \
    QuicCrxCompactARM64CopyPhase QuicCrxCompactARM64CompactPhase \
    QuicCrxCompactARM64Run QuicCrxCompactARM64Expected \
    QuicCrxCompactARM64Metadata QuicCrxCompactARM64Output \
    QuicCrxCompactARM64Trace QuicCrxCompactARM64Bounds \
    QuicCrxCompactARM64Public QuicCrxCompactARM64Observation \
    QuicCrxCompactARM64Equal > arm64-build.log 2>&1 &
pids+=($!)
build_proofs QuicCrxCompactX86Fetch QuicCrxCompactX86Count \
    QuicCrxCompactX86Copy QuicCrxCompactX86Memory \
    QuicCrxCompactX86Scalar QuicCrxCompactX86Compare \
    QuicCrxCompactX86Test QuicCrxCompactX86FirstGuard \
    QuicCrxCompactX86TailArith QuicCrxCompactX86Arithmetic \
    QuicCrxCompactX86Absolute QuicCrxCompactX86Tail \
    QuicCrxCompactX86ReadOnly QuicCrxCompactX86Stores \
    QuicCrxCompactX86Publish QuicCrxCompactX86CopyPhase \
    QuicCrxCompactX86ShiftHead QuicCrxCompactX86ShiftLoop \
    QuicCrxCompactX86RetireHead QuicCrxCompactX86Slide \
    QuicCrxCompactX86Rewrite QuicCrxCompactX86Stack \
    QuicCrxCompactX86ScanNext QuicCrxCompactX86ScanLoop \
    QuicCrxCompactX86ScanReference QuicCrxCompactX86Head \
    QuicCrxCompactX86Return QuicCrxCompactX86ScanStart \
    QuicCrxCompactX86RangeHead QuicCrxCompactX86Validation \
    QuicCrxCompactX86ValidationReference QuicCrxCompactX86Prepared \
    QuicCrxCompactX86CompactRun QuicCrxCompactX86Outside \
    QuicCrxCompactX86MemBridge QuicCrxCompactX86Metadata QuicCrxCompactX86Footprint \
    QuicCrxCompactX86Run QuicCrxCompactX86Output \
    QuicCrxCompactX86Public QuicCrxCompactX86Observation \
    QuicCrxCompactX86Trace QuicCrxCompactX86CountResult \
    QuicCrxCompactX86Equal > x86-build.log 2>&1 &
pids+=($!)
build_proofs QuicCrxCompactRISCV64Fetch QuicCrxCompactRISCV64Steps \
    QuicCrxCompactRISCV64Scalar QuicCrxCompactRISCV64Memory \
    QuicCrxCompactRISCV64Cursor QuicCrxCompactRISCV64Header \
    QuicCrxCompactRISCV64CountResult QuicCrxCompactRISCV64Start \
    QuicCrxCompactRISCV64Bounds QuicCrxCompactRISCV64BoundsResult \
    QuicCrxCompactRISCV64Empty QuicCrxCompactRISCV64First \
    QuicCrxCompactRISCV64FirstGuard QuicCrxCompactRISCV64ReadSafety \
    QuicCrxCompactRISCV64ScanReference QuicCrxCompactRISCV64ScanCounter \
    QuicCrxCompactRISCV64ScanNext QuicCrxCompactRISCV64ScanLoop \
    QuicCrxCompactRISCV64Validate QuicCrxCompactRISCV64Decision \
    QuicCrxCompactRISCV64Rollback QuicCrxCompactRISCV64Store \
    QuicCrxCompactRISCV64Byte QuicCrxCompactRISCV64CopyByte \
    QuicCrxCompactRISCV64CopyLoop QuicCrxCompactRISCV64Publish \
    QuicCrxCompactRISCV64CopySafe QuicCrxCompactRISCV64ShiftHead \
    QuicCrxCompactRISCV64ShiftCounter QuicCrxCompactRISCV64ShiftNext \
    QuicCrxCompactRISCV64ShiftLoop QuicCrxCompactRISCV64Retire \
    QuicCrxCompactRISCV64SlidePair QuicCrxCompactRISCV64SlideLoop \
    QuicCrxCompactRISCV64Rewrite QuicCrxCompactRISCV64Output \
    QuicCrxCompactRISCV64Execution QuicCrxCompactRISCV64Run \
    QuicCrxCompactRISCV64Public QuicCrxCompactRISCV64Observation \
    QuicCrxCompactRISCV64Effects QuicCrxCompactRISCV64Trace \
    QuicCrxCompactRISCV64Equal > rv64-build.log 2>&1 &
pids+=($!)
status=0
for pid in "${pids[@]}"; do wait "$pid" || status=1; done
cat arm64-build.log x86-build.log rv64-build.log
if ((status)); then exit "$status"; fi
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

for isacase in ARM64:ARM64 X86:X86_64 RISCV64:RISCV64; do
    proof=${isacase%%:*}
    subject=${isacase#*:}
    profiles=(linux)
    if [[ $subject != RISCV64 ]]; then profiles+=(macos windows); fi
    for profile in "${profiles[@]}"; do
        timeout 480 lean -M 6000 --run "$repo/tests/runner/lean/CheckScoped.lean" \
            "Proofs.QuicCrxCompact${proof}Equal" "Expected.QuicCrxCompact${subject}" \
            "Quic.CrxCompact.${subject}.${profile}Equal" "Quic.CrxCompact.${subject}.${profile^}Expected"
    done
done

pids=()
for name in ARM64Equal ARM64Empty X86Equal RISCV64Equal; do
    (
        timeout 1200 leanchecker --fresh "Proofs.QuicCrxCompact$name"
        printf 'PASS fresh kernel replay %s\n' "$name"
    ) > "$name-check.log" 2>&1 &
    pids+=($!)
done
status=0
for pid in "${pids[@]}"; do wait "$pid" || status=1; done
cat *-check.log
if ((status)); then exit "$status"; fi
cat > Axioms.lean <<'LEAN'
import Proofs.QuicCrxCompactARM64Equal
import Proofs.QuicCrxCompactARM64Empty
import Proofs.QuicCrxCompactX86Equal
import Proofs.QuicCrxCompactRISCV64Equal

#print axioms Quic.CrxCompact.ARM64.linuxEqual
#print axioms Quic.CrxCompact.ARM64.macosEqual
#print axioms Quic.CrxCompact.ARM64.windowsEqual
#print axioms Quic.CrxCompact.ARM64.excessiveCountAll
#print axioms Quic.CrxCompact.ARM64.copyLoop
#print axioms Quic.CrxCompact.ARM64.publishStep
#print axioms Quic.CrxCompact.ARM64.returnStep
#print axioms Quic.CrxCompact.ARM64.shiftFirstRange
#print axioms Quic.CrxCompact.ARM64.shiftCurrentRange
#print axioms Quic.CrxCompact.ARM64.rangeCounterStep
#print axioms Quic.CrxCompact.ARM64.readNextRange
#print axioms Quic.CrxCompact.ARM64.retireEntry
#print axioms Quic.CrxCompact.ARM64.slideOne
#print axioms Quic.CrxCompact.ARM64.slideExit
#print axioms Quic.CrxCompact.ARM64.readHeader
#print axioms Quic.CrxCompact.ARM64.validateTail
#print axioms Quic.CrxCompact.ARM64.checkTailReference
#print axioms Quic.CrxCompact.ARM64.emptyCountReturn
#print axioms Quic.CrxCompact.compactRanges
#print axioms Quic.CrxCompact.absoluteEndCheck
#print axioms Quic.CrxCompact.X86_64.fetchImage
#print axioms Quic.CrxCompact.X86_64.linuxEqual
#print axioms Quic.CrxCompact.X86_64.macosEqual
#print axioms Quic.CrxCompact.X86_64.windowsEqual
#print axioms Quic.CrxCompact.RISCV64.decodeFetched
#print axioms Quic.CrxCompact.RISCV64.storeObserverDistinct
#print axioms Quic.CrxCompact.RISCV64.excessiveCountAll
#print axioms Quic.CrxCompact.RISCV64.emptyAll
#print axioms Quic.CrxCompact.RISCV64.checkBounds
#print axioms Quic.CrxCompact.RISCV64.scanAll
#print axioms Quic.CrxCompact.RISCV64.validate
#print axioms Quic.CrxCompact.RISCV64.unchangedAll
#print axioms Quic.CrxCompact.RISCV64.transfer
#print axioms Quic.CrxCompact.RISCV64.transferSafe
#print axioms Quic.CrxCompact.RISCV64.rewriteRanges
#print axioms Quic.CrxCompact.RISCV64.outputExpected
#print axioms Quic.CrxCompact.RISCV64.allPaths
#print axioms Quic.CrxCompact.RISCV64.canonicalTracePublic
#print axioms Quic.CrxCompact.RISCV64.linuxEqual
LEAN
timeout 90 lean -M 6000 Axioms.lean > axioms.txt
cat axioms.txt
python3 - <<'PY'
import re
from pathlib import Path
reports = Path("axioms.txt").read_text().splitlines()
assert len(reports) == 39
for report in reports:
    if report.endswith("does not depend on any axioms"):
        continue
    match = re.fullmatch(r"'.+' depends on axioms: \[(.*)\]", report)
    assert match and set(match[1].split(", ")) <= {"Classical.choice", "propext", "Quot.sound"}, report
PY

cat > Image.lean <<'LEAN'
import Expected.QuicCrxCompactLinked

open Quic.CrxCompact
open Quic.Put24.Contract (Profile)

def main : IO Unit := do
  let profiles : List (String × Profile) :=
    [("linux-arm64", .linuxArm), ("macos-arm64", .macosArm), ("windows-arm64", .windowsArm),
     ("linux-x86_64", .linuxX86), ("macos-x86_64", .macosX86), ("windows-x86_64", .windowsX86),
     ("linux-riscv64", .linuxRV)]
  for (name, profile) in profiles do
    let i := linkedImage profile
    IO.FS.writeBinFile (name ++ ".bin") ⟨i.bytes.toArray⟩
    IO.FS.writeBinFile (name ++ ".call") ⟨i.callBytes.toArray⟩
    IO.FS.writeBinFile (name ++ ".resume") ⟨i.resumeBytes.toArray⟩
    IO.println s!"{name} {i.entry.toNat} {i.call.toNat}"
LEAN
timeout 90 lean -M 6000 --run Image.lean > sites.txt
python3 "$repo/tests/verification/check_crx_compact_linked.py" "$evidence" "$PWD"
timeout 480 lean -M 6000 --run "$repo/tests/runner/lean/CrxCompactVectors.lean"

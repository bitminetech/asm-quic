#!/bin/sh
# Replay the registered scoped statements on the sealed ARM64 kernel.
# Arguments are the Lean bin directory, ARM64 ISA oleans, sealed expected source tar,
# ARM/x86 trace expected tar, and pinned ETHLIB ByteOrder.lean.
# The final arguments are the sealed byte correspondence and lease source tars
# followed by the independently extracted linked image and corrected ARM64 model tar.
set -eu

lean_bin=$1
isa=$2
expected=$3
trace=$4
byteorder=$5
byte_expected=${6}
lease_expected=${7}
image=${8}
mask_expected=${9}
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)

check_sha() {
    actual=$(sha256sum "$1")
    test "${actual%% *}" = "$2"
}

check_sha "$expected" 2c32c7ed8e34b3addbbda5d03c31282269c94af6513beee5356a84f5f4c1fdc9
check_sha "$trace" 838ce63aebbfcb390929732f8f96ebc3c49b824d687b03e8d3906d5f70fa689b
check_sha "$byteorder" 79237e22bd0686015131334e403955e5b2e178dd89d391cb20aeede85fd92cfd
check_sha "$byte_expected" 50bfd3556afbed47a5b803507f2fc9a2ee5974c0087dd7326fb14a884a9c733d
check_sha "$lease_expected" 6544d0b3d35c7e2987560ac93dc89c1d62f22a6e92184765b472982c6bfd4da1
check_sha "$image" b289c75b6b1071a33cbe22b0cc732cee6b9a318004f69506668bca873e40b471
check_sha "$mask_expected" f6652a00b78fed0f06c68577e0b7a257bdcc0f023c18131019db7534e9686585
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
cd "$scratch"
tar -xf "$expected"
tar -xf "$trace"
tar -xf "$byte_expected"
tar -xf "$lease_expected"
tar -xf "$mask_expected"
mkdir -p lean/EthLib/Base oleans/Reference oleans/Expected oleans/Models oleans/Proofs oleans/EthLib/Base
cp "$byteorder" lean/EthLib/Base/ByteOrder.lean
export PATH="$lean_bin:$PATH"
export LEAN_PATH="$scratch/oleans:$isa"
lean --version
cd lean

compile() {
    lean -o "$scratch/oleans/$1.olean" "$1.lean"
}

compile EthLib/Base/ByteOrder
compile Proofs/Baseline
compile Expected/QuicPut24Contract
compile Reference/QuicRingTidy
compile Expected/QuicRingTidyContract
compile Expected/QuicRingTidyLinked
compile Models/QuicRingTidyARM64
compile Expected/QuicRingTidyARM64
compile Expected/QuicRingTidyARM64Trace
for name in QuicRingTidyReference QuicRingTidyLinked QuicRingTidyARM64; do
    cp "$root/lean/Proofs/$name.lean" "Proofs/$name.lean"
    compile "Proofs/$name"
done

compile Expected/QuicRingTidyByteBridge
compile Expected/QuicRingTidyARM64Bytes
for name in QuicRingTidyByteBridge QuicRingTidyARM64Bytes; do
    cp "$root/lean/Proofs/$name.lean" "Proofs/$name.lean"
    compile "Proofs/$name"
done

compile Expected/QuicRingTidyLease
compile Expected/QuicRingTidyARM64Lease
for name in QuicRingTidyLease QuicRingTidyARM64Lease; do
    cp "$root/lean/Proofs/$name.lean" "Proofs/$name.lean"
    compile "Proofs/$name"
done

cat > Audit.lean <<'LEAN'
import Proofs.QuicRingTidyARM64Lease
import Proofs.QuicRingTidyARM64Bytes
open Quic.RingTidy

example : ScanExpected := scan_matches_reference
example : ByteEffectsExpected := byte_effects
example : Linked.TargetsExpected := Linked.targets_match
example : Linked.LoadedTargetExpected := Linked.loaded_target
example : ARM64.LinkedExecutionExpected .linuxArm := ARM64.linux_execution
example : ARM64.LinkedExecutionExpected .macosArm := ARM64.macos_execution
example : ARM64.LinkedExecutionExpected .windowsArm := ARM64.windows_execution
example : ARM64.TraceScratchExpected := ARM64.trace_scratch
#print axioms ARM64.trace_scratch
example : ARM64.TraceExecutionExpected := ARM64.trace_execution
example : ARM64.TraceNoninterferenceExpected := ARM64.trace_noninterference
example : ARM64.ByteCorrespondenceExpected := ARM64.byte_correspondence
example : ARM64.ObservedDataLeaseExpected := ARM64.observed_data_lease
#print axioms ARM64.observed_data_lease
#print axioms ARM64.byte_correspondence
#print axioms ARM64.trace_execution
#print axioms ARM64.trace_noninterference
#print axioms scan_matches_reference
#print axioms byte_effects
#print axioms Linked.targets_match
#print axioms Linked.loaded_target
#print axioms ARM64.linux_execution
#print axioms ARM64.macos_execution
#print axioms ARM64.windows_execution

def main : IO Unit := do
  let bytes := ARM64.words.flatMap fun word =>
    (List.range 4).map fun i => UInt8.ofNat (word.toNat >>> (8 * i))
  IO.FS.writeBinFile "image.bin" ⟨bytes.toArray⟩
LEAN
lean --run Audit.lean > axioms.log || { cat axioms.log; exit 1; }
cat axioms.log
python3 - <<'PY'
import re
from pathlib import Path

output = Path("axioms.log").read_text()
audits = re.findall(r"depends on axioms: \[([^]]*)\]", output)
assert len(audits) == 12, output
allowed = {"propext", "Classical.choice", "Quot.sound"}
for audit in audits:
    axioms = set(map(str.strip, audit.split(",")))
    assert axioms <= allowed, axioms - allowed
PY
cmp "$image" image.bin
echo "Lean ARM64 byte image matches independent extraction"
for name in QuicRingTidyReference QuicRingTidyLinked QuicRingTidyARM64; do
    leanchecker "Proofs.$name"
    echo "Fresh kernel passed Proofs.$name"
done

leanchecker Proofs.QuicRingTidyByteBridge
echo "Fresh kernel passed Proofs.QuicRingTidyByteBridge"
leanchecker Proofs.QuicRingTidyARM64Bytes
echo "Fresh kernel passed Proofs.QuicRingTidyARM64Bytes"
leanchecker Proofs.QuicRingTidyLease
echo "Fresh kernel passed Proofs.QuicRingTidyLease"
leanchecker Proofs.QuicRingTidyARM64Lease
echo "Fresh kernel passed Proofs.QuicRingTidyARM64Lease"

if [ -n "${RING_TIDY_REPLAY_OLEANS:-}" ]; then
    mkdir -p "$RING_TIDY_REPLAY_OLEANS"
    cp -R "$scratch/oleans/." "$RING_TIDY_REPLAY_OLEANS/"
fi

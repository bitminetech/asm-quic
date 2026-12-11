#!/bin/sh
# Arguments are Lean bin, x86 ISA oleans, shared expected tar, x86 expected tar,
# x86 bound and ARM/x86 trace expected tars, ByteOrder.lean, and the linked image.
# The final arguments are the sealed byte correspondence and lease source tars.
set -eu
lean_bin=$1
isa=$2
shared=$3
expected=$4
bound=$5
trace=$6
byteorder=$7
image=$8
byte_expected=${9}
lease_expected=${10}
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)

check_sha() {
    actual=$(sha256sum "$1")
    test "${actual%% *}" = "$2"
}

check_sha "$shared" 2c32c7ed8e34b3addbbda5d03c31282269c94af6513beee5356a84f5f4c1fdc9
check_sha "$expected" 6ee77a024c70cf154f74bce0824f4acd6a5329b5c2c1172cda2b3d2bff6571f2
check_sha "$bound" 9867b2a1bf23fa5189ba912dc55ab6feac3792e42d7230cab2e6393e4a385e6c
check_sha "$trace" 838ce63aebbfcb390929732f8f96ebc3c49b824d687b03e8d3906d5f70fa689b
check_sha "$byteorder" 79237e22bd0686015131334e403955e5b2e178dd89d391cb20aeede85fd92cfd
check_sha "$image" a251c4cf05d0e9cac934fd88c179b91f360acdd1e1ccbb3efb1285fe5f69fbff
check_sha "$byte_expected" 50bfd3556afbed47a5b803507f2fc9a2ee5974c0087dd7326fb14a884a9c733d
check_sha "$lease_expected" 6544d0b3d35c7e2987560ac93dc89c1d62f22a6e92184765b472982c6bfd4da1
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
cd "$scratch"
tar -xf "$shared"
tar -xf "$expected"
tar -xf "$bound"
tar -xf "$trace"
tar -xf "$byte_expected"
tar -xf "$lease_expected"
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
compile Models/QuicRingTidyX86_64
compile Expected/QuicRingTidyX86
compile Expected/QuicRingTidyX86Bound
compile Expected/QuicRingTidyX86Trace
for name in QuicRingTidyReference QuicRingTidyLinked QuicRingTidyX86; do
    cp "$root/lean/Proofs/$name.lean" "Proofs/$name.lean"
    compile "Proofs/$name"
done

compile Expected/QuicRingTidyByteBridge
compile Expected/QuicRingTidyX86Bytes
for name in QuicRingTidyByteBridge QuicRingTidyX86Bytes; do
    cp "$root/lean/Proofs/$name.lean" "Proofs/$name.lean"
    compile "Proofs/$name"
done

compile Expected/QuicRingTidyLease
compile Expected/QuicRingTidyX86Lease
for name in QuicRingTidyLease QuicRingTidyX86Lease; do
    cp "$root/lean/Proofs/$name.lean" "Proofs/$name.lean"
    compile "Proofs/$name"
done

cat > Audit.lean <<'LEAN'
import Proofs.QuicRingTidyX86Lease
import Proofs.QuicRingTidyX86Bytes
open Quic.RingTidy.X86_64
example : LinkedExecutionExpected .linuxX86 := linux_execution
example : LinkedExecutionExpected .macosX86 := macos_execution
example : LinkedExecutionExpected .windowsX86 := windows_execution
example : TightLinkedExecutionExpected .linuxX86 := linux_tight_execution
example : TightLinkedExecutionExpected .macosX86 := macos_tight_execution
example : TightLinkedExecutionExpected .windowsX86 := windows_tight_execution
example : TraceExecutionExpected := trace_execution
example : TraceNoninterferenceExpected := trace_noninterference
example : ByteCorrespondenceExpected := byte_correspondence
example : ObservedDataLeaseExpected := observed_data_lease
#print axioms observed_data_lease
#print axioms byte_correspondence
#print axioms trace_execution
#print axioms trace_noninterference
#print axioms linux_tight_execution
#print axioms macos_tight_execution
#print axioms windows_tight_execution
#print axioms linux_execution
#print axioms macos_execution
#print axioms windows_execution
def main : IO Unit := IO.FS.writeBinFile "image.bin" ⟨byteImage.toArray⟩
LEAN
lean --run Audit.lean > axioms.log
cat axioms.log
python3 - <<'PY'
import re
from pathlib import Path

output = Path("axioms.log").read_text()
audits = re.findall(r"depends on axioms: \[([^]]*)\]", output)
assert len(audits) == 10, output
allowed = {"propext", "Classical.choice", "Quot.sound"}
for audit in audits:
    axioms = set(map(str.strip, audit.split(",")))
    assert axioms <= allowed, axioms - allowed
PY
cmp "$image" image.bin
echo "Lean x86-64 byte image matches independent extraction"
leanchecker Proofs.QuicRingTidyX86
echo "Fresh kernel passed Proofs.QuicRingTidyX86"

leanchecker Proofs.QuicRingTidyByteBridge
echo "Fresh kernel passed Proofs.QuicRingTidyByteBridge"
leanchecker Proofs.QuicRingTidyX86Bytes
echo "Fresh kernel passed Proofs.QuicRingTidyX86Bytes"
leanchecker Proofs.QuicRingTidyLease
echo "Fresh kernel passed Proofs.QuicRingTidyLease"
leanchecker Proofs.QuicRingTidyX86Lease
echo "Fresh kernel passed Proofs.QuicRingTidyX86Lease"

if [ -n "${RING_TIDY_REPLAY_OLEANS:-}" ]; then
    mkdir -p "$RING_TIDY_REPLAY_OLEANS"
    cp -R "$scratch/oleans/." "$RING_TIDY_REPLAY_OLEANS/"
fi

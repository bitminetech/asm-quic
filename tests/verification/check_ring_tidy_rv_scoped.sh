#!/bin/sh
# Arguments are Lean bin, RV64GC ISA oleans, the sealed shared and RV64GC
# fetch, prefix, suffix and full archives, ByteOrder.lean, and the linked body.
# The final arguments are the sealed byte correspondence, trace and lease source tars.
set -eu
lean_bin=$1
isa=$2
shared=$3
expected=$4
prefix=$5
suffix=$6
full=$7
byteorder=$8
image=$9
byte_expected=${10}
trace_expected=${11}
lease_expected=${12}
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)

check_sha() {
    actual=$(sha256sum "$1")
    test "${actual%% *}" = "$2"
}

check_sha "$shared" 2c32c7ed8e34b3addbbda5d03c31282269c94af6513beee5356a84f5f4c1fdc9
check_sha "$expected" 7a6dc6572c16b6f5a1dd2a869fec25d5823c6c011a846d7e14aacb1cfaf44a96
check_sha "$prefix" 1645679b7611a92fc1913e697495cd75318839914eb3af604b9f811eadbfa7c4
check_sha "$suffix" 1c99359a880ea4683f5c781dcf38d2085e548a62f429017873f2c2e2839d138b
check_sha "$full" 6ab4802e776a5841d9fd159043452458dcf9b5ce7d2dbcc0d3ca94df48d4d3a2
check_sha "$byteorder" 79237e22bd0686015131334e403955e5b2e178dd89d391cb20aeede85fd92cfd
check_sha "$image" 1fa93899270d59d705eaa5de3f74b5389e35170f419f97230f74091f4004d83f
check_sha "$byte_expected" 50bfd3556afbed47a5b803507f2fc9a2ee5974c0087dd7326fb14a884a9c733d
check_sha "$trace_expected" 9914514f6683d78e5fc568005694303dc762f65b80ad4b99b3853dd0bccc41df
check_sha "$lease_expected" 6544d0b3d35c7e2987560ac93dc89c1d62f22a6e92184765b472982c6bfd4da1
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
cd "$scratch"
tar -xf "$shared"
tar -xf "$expected"
tar -xf "$prefix"
tar -xf "$suffix"
tar -xf "$full"
tar -xf "$byte_expected"
tar -xf "$lease_expected"
tar -xf "$trace_expected"
mkdir -p oleans/Expected oleans/Models oleans/Proofs oleans/Reference oleans/EthLib/Base lean/EthLib/Base
cp "$byteorder" lean/EthLib/Base/ByteOrder.lean
ln -s "$isa/Models/RISCV64LinuxRAM.olean" oleans/Models/RISCV64LinuxRAM.olean
ln -s "$isa/Models/RISCV64StableRAM.olean" oleans/Models/RISCV64StableRAM.olean
export PATH="$lean_bin:$PATH"
export LEAN_PATH="$scratch/oleans:$isa"
lean --version
cd lean

compile() {
    lean -s 65536 -o "$scratch/oleans/$1.olean" "$1.lean"
}

compile EthLib/Base/ByteOrder
compile Proofs/Baseline
compile Expected/QuicPut24Contract
compile Reference/QuicRingTidy
compile Expected/QuicRingTidyContract
compile Expected/QuicRingTidyLinked
for name in QuicRingTidyLinked QuicRingTidyReference; do
    cp "$root/lean/Proofs/$name.lean" "Proofs/$name.lean"
    compile "Proofs/$name"
done
compile Proofs/RISCV64LinuxRAM
compile Models/QuicRingTidyRISCV64
compile Expected/QuicRingTidyRV
cp "$root/lean/Proofs/QuicRingTidyRV.lean" Proofs/QuicRingTidyRV.lean
compile Proofs/QuicRingTidyRV
compile Models/QuicRingTidyRVPrefix
compile Expected/QuicRingTidyRVPrefix
compile Models/RISCV64WordRAM
compile Proofs/RISCV64StableRAM
compile Proofs/RISCV64WordRAM
compile Models/QuicRingTidyRVSuffix
compile Expected/QuicRingTidyRVSuffix
compile Models/QuicRingTidyRVScan
compile Expected/QuicRingTidyRVScan
compile Expected/QuicRingTidyRVFull
compile Expected/QuicRingTidyRVTrace
for name in QuicRingTidyRVObserve QuicRingTidyRVPrefix QuicRingTidyRVSuffix QuicRingTidyRVScan QuicRingTidyRVFull; do
    cp "$root/lean/Proofs/$name.lean" "Proofs/$name.lean"
    compile "Proofs/$name"
done

compile Expected/QuicRingTidyByteBridge
compile Expected/QuicRingTidyRVBytes
for name in QuicRingTidyByteBridge QuicRingTidyRVBytes; do
    cp "$root/lean/Proofs/$name.lean" "Proofs/$name.lean"
    compile "Proofs/$name"
done

compile Expected/QuicRingTidyLease
compile Expected/QuicRingTidyRVLease
for name in QuicRingTidyLease QuicRingTidyRVLease; do
    cp "$root/lean/Proofs/$name.lean" "Proofs/$name.lean"
    compile "Proofs/$name"
done

cat > Audit.lean <<'LEAN'
import Proofs.QuicRingTidyRVLease
import Proofs.QuicRingTidyRVBytes
open Quic.RingTidy.RISCV64
example : OffsetsExpected := offsets_match
example : DecodeExpected := decode_image
example : FetchExpected := fetch_image
example : PrefixExecutionExpected := prefix_execution
example : SuffixExecutionExpected := suffix_execution
example : ScanExecutionExpected := scan_execution
example : FullExecutionExpected := full_execution
example : LinkedFullExecutionExpected := linked_full_execution
example : ByteCorrespondenceExpected := byte_correspondence
example : ScanTraceExpected := scan_trace
example : TraceExecutionExpected := trace_execution
example : TraceNoninterferenceExpected := trace_noninterference
#print axioms scan_trace
#print axioms trace_execution
#print axioms trace_noninterference
example : ObservedDataLeaseExpected := observed_data_lease
#print axioms observed_data_lease
#print axioms byte_correspondence
#print axioms offsets_match
#print axioms decode_image
#print axioms fetch_image
#print axioms prefix_execution
#print axioms suffix_execution
#print axioms scan_execution
#print axioms full_execution
#print axioms linked_full_execution
def main : IO Unit := IO.FS.writeBinFile "image.bin" ⟨byteImage.toArray⟩
LEAN
lean --run Audit.lean > axioms.log
cat axioms.log
python3 - <<'PY'
import re
from pathlib import Path

output = Path("axioms.log").read_text()
audits = re.findall(r"depends on axioms: \[([^]]*)\]", output)
assert len(audits) + output.count("does not depend on any axioms") == 13, output
allowed = {"propext", "Classical.choice", "Quot.sound"}
for audit in audits:
    axioms = set(filter(None, map(str.strip, audit.split(","))))
    assert axioms <= allowed, axioms - allowed
PY
cmp "$image" image.bin
echo "Lean RV64GC byte image matches independent extraction"
leanchecker Proofs.QuicRingTidyRV
echo "Fresh kernel passed Proofs.QuicRingTidyRV"
leanchecker Proofs.QuicRingTidyRVObserve
echo "Fresh kernel passed Proofs.QuicRingTidyRVObserve"
leanchecker Proofs.QuicRingTidyRVPrefix
echo "Fresh kernel passed Proofs.QuicRingTidyRVPrefix"
leanchecker Proofs.QuicRingTidyRVSuffix
echo "Fresh kernel passed Proofs.QuicRingTidyRVSuffix"
leanchecker Proofs.QuicRingTidyRVScan
echo "Fresh kernel passed Proofs.QuicRingTidyRVScan"
leanchecker Proofs.QuicRingTidyRVFull
echo "Fresh kernel passed Proofs.QuicRingTidyRVFull"

leanchecker Proofs.QuicRingTidyByteBridge
echo "Fresh kernel passed Proofs.QuicRingTidyByteBridge"
leanchecker Proofs.QuicRingTidyRVBytes
echo "Fresh kernel passed Proofs.QuicRingTidyRVBytes"
leanchecker Proofs.QuicRingTidyLease
echo "Fresh kernel passed Proofs.QuicRingTidyLease"
leanchecker Proofs.QuicRingTidyRVLease
echo "Fresh kernel passed Proofs.QuicRingTidyRVLease"

if [ -n "${RING_TIDY_REPLAY_OLEANS:-}" ]; then
    mkdir -p "$RING_TIDY_REPLAY_OLEANS"
    cp -R "$scratch/oleans/." "$RING_TIDY_REPLAY_OLEANS/"
fi

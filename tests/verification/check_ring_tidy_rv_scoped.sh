#!/bin/sh
# Arguments are Lean bin, RV64GC ISA oleans, sealed RV64GC expected source tar,
# and the independently extracted linked RV64GC body.
set -eu
lean_bin=$1
isa=$2
expected=$3
image=$4
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)

check_sha() {
    actual=$(sha256sum "$1")
    test "${actual%% *}" = "$2"
}

check_sha "$expected" 7a6dc6572c16b6f5a1dd2a869fec25d5823c6c011a846d7e14aacb1cfaf44a96
check_sha "$image" 1fa93899270d59d705eaa5de3f74b5389e35170f419f97230f74091f4004d83f
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
cd "$scratch"
tar -xf "$expected"
mkdir -p oleans/Expected oleans/Models oleans/Proofs
ln -s "$isa/Models/RISCV64LinuxRAM.olean" oleans/Models/RISCV64LinuxRAM.olean
export PATH="$lean_bin:$PATH"
export LEAN_PATH="$scratch/oleans:$isa"
lean --version
cd lean

compile() {
    lean -o "$scratch/oleans/$1.olean" "$1.lean"
}

compile Proofs/RISCV64LinuxRAM
compile Models/QuicRingTidyRISCV64
compile Expected/QuicRingTidyRV
cp "$root/lean/Proofs/QuicRingTidyRV.lean" Proofs/QuicRingTidyRV.lean
compile Proofs/QuicRingTidyRV

cat > Audit.lean <<'LEAN'
import Proofs.QuicRingTidyRV
open Quic.RingTidy.RISCV64
example : OffsetsExpected := offsets_match
example : DecodeExpected := decode_image
example : FetchExpected := fetch_image
#print axioms offsets_match
#print axioms decode_image
#print axioms fetch_image
def main : IO Unit := IO.FS.writeBinFile "image.bin" ⟨byteImage.toArray⟩
LEAN
lean --run Audit.lean > axioms.log
cat axioms.log
python3 - <<'PY'
import re
from pathlib import Path

output = Path("axioms.log").read_text()
audits = re.findall(r"depends on axioms: \[([^]]*)\]", output)
assert len(audits) + output.count("does not depend on any axioms") == 3, output
allowed = {"propext", "Classical.choice", "Quot.sound"}
for audit in audits:
    axioms = set(filter(None, map(str.strip, audit.split(","))))
    assert axioms <= allowed, axioms - allowed
PY
cmp "$image" image.bin
echo "Lean RV64GC byte image matches independent extraction"
leanchecker Proofs.QuicRingTidyRV
echo "Fresh kernel passed Proofs.QuicRingTidyRV"

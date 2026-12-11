#!/bin/sh
# Replay the registered baseline using fresh scoped replay outputs and pinned ISA kernels.
# Arguments: Lean bin, registration expected tar, ARM64 oleans, x86 oleans, RV oleans,
# then the three scoped output roots in the same order. All paths are absolute.
set -eu

lean_bin=$1
expected=$2
arm_isa=$3
x86_isa=$4
rv_isa=$5
arm_oleans=$6
x86_oleans=$7
rv_oleans=$8
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)

actual=$(sha256sum "$expected")
test "${actual%% *}" = 8f5fcb3284da3a460281d50e1a97095087ac1771e9407e9a779e3dcbec24c70e
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
cd "$scratch"
tar -xf "$expected"
mkdir -p oleans/Expected oleans/Proofs lean/Proofs
cp "$root/lean/Proofs/QuicRingTidyRegistered.lean" lean/Proofs/QuicRingTidyRegistered.lean

# Lean resolves project modules through the first matching package root.
# Merge only the three fresh checked outputs into this disposable directory.
for scoped in "$arm_oleans" "$x86_oleans" "$rv_oleans"; do
    cp -R "$scoped/." oleans/
done

export PATH="$lean_bin:$PATH"
export LEAN_PATH="$scratch/oleans:$arm_isa:$x86_isa:$rv_isa"
lean --version
lean -s 65536 -o oleans/Expected/QuicRingTidyRegistered.olean lean/Expected/QuicRingTidyRegistered.lean
lean -s 65536 -o oleans/Proofs/QuicRingTidyRegistered.olean lean/Proofs/QuicRingTidyRegistered.lean

cat > Audit.lean <<'LEAN'
import Proofs.QuicRingTidyRegistered
open Quic.RingTidy.Registered

example : LinuxArm64Expected := linuxArm64_equal
example : WindowsArm64Expected := windowsArm64_equal
example : MacosArm64Expected := macosArm64_equal
example : LinuxX86Expected := linuxX86_equal
example : WindowsX86Expected := windowsX86_equal
example : MacosX86Expected := macosX86_equal
example : LinuxRV64Expected := linuxRV64_equal
#print axioms linuxArm64_equal
#print axioms windowsArm64_equal
#print axioms macosArm64_equal
#print axioms linuxX86_equal
#print axioms windowsX86_equal
#print axioms macosX86_equal
#print axioms linuxRV64_equal
LEAN
lean -s 65536 Audit.lean > axioms.log || { cat axioms.log; exit 1; }
cat axioms.log
python3 - <<'PY'
import re
from pathlib import Path

audits = re.findall(r"depends on axioms: \[([^]]*)\]", Path("axioms.log").read_text())
assert len(audits) == 7, audits
allowed = {"propext", "Classical.choice", "Quot.sound"}
for audit in audits:
    axioms = set(filter(None, map(str.strip, audit.split(","))))
    assert axioms <= allowed, axioms - allowed
PY
leanchecker Proofs.QuicRingTidyRegistered
echo "Fresh kernel passed Proofs.QuicRingTidyRegistered"

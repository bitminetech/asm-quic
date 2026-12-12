#!/usr/bin/env bash
# Rebuild the independently sealed low-s reference closure and check the theorem.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(cd -- "${1:?usage: replay_low_s_reference.sh EVIDENCE_ROOT LEAN_BIN}/trusted" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
export PATH="$lean_bin:$PATH"
lean --version

expected="$trusted/low-s-all-57ed994/source.tar"
frozen="$trusted/low-s-reference-3e54ca6/source.tar"
printf '%s  %s\n' 4596ab54ae5c28065d14c000d10578577a4c5bf0ac8ec22876471c1725dab9a5 "$expected" |
  sha256sum -c
printf '%s  %s\n' 07ce4373a03089e7005947426e3aa608a5adf7bd91e155a3f448e1d1d41ba351 "$frozen" |
  sha256sum -c
out=$(mktemp -d "${TMPDIR:-/tmp}/quic-low-s-reference.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"
cd "$out"
export LEAN_PATH="$out/oleans"
tar -xf "$expected"
for source in lean/Reference/QuicLowS.lean lean/Requirements/QuicLowS.lean; do
  tar -xOf "$frozen" "$source" | cmp - "$source"
done
test "$(git -C "$trusted/ethlib-c8ebfed" rev-parse HEAD)" = c8ebfeda63e6603abb6e4db4531f2888bc6b49ec

python3 - "$trusted/ethlib-c8ebfed" <<'PYTHON'
from pathlib import Path
import re
import subprocess
import sys

source = Path("lean/Imports/ethlib")
original = Path(sys.argv[1])
seen = set()

def import_module(name):
    relative = Path(*name.split(".")).with_suffix(".lean")
    if relative in seen or not (source / relative).is_file():
        return
    seen.add(relative)
    vendor = (original / relative).read_text()
    if relative.as_posix() == "EthLib/Cryptography/Secp256k1/Montgomery.lean":
        vendor = (vendor.replace("dite_eq_left", "dif_pos").replace("dite_eq_right", "dif_neg")
                  .replace("ite_eq_left", "if_pos").replace("ite_eq_right", "if_neg")
                  .replace("  rw [Nat.mul_add] at hmul",
                           "  dsimp only at hmul\n  rw [Nat.mul_add] at hmul", 1))
    checked = source / relative
    if vendor != checked.read_text():
        raise ValueError(f"unexpected ETHLIB changes in {relative}")
    for dependency in re.findall(r"^(?:public )?import (\S+)", vendor, re.MULTILINE):
        if dependency.startswith("EthLib."):
            import_module(dependency)
    output = Path("oleans") / relative.with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["lean", "-j2", "-M", "16000", "-o", str(output), str(checked)], check=True)

import_module("EthLib.Cryptography.Secp256k1.Sign")
assert len(seen) == 26
print("PASS 26 pinned ETHLIB modules and exact proof compatibility edits")
PYTHON

build() {
  local module=$1
  mkdir -p "oleans/${module%/*}"
  lean -j2 -M 16000 -o "oleans/$module.olean" "lean/$module.lean"
}
for module in Reference/QuicLowS Requirements/QuicLowS Expected/QuicLowSReference; do
  build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

test ! -e lean/Proofs/QuicLowSReference.lean
cp "$repo/lean/Proofs/QuicLowSReference.lean" lean/Proofs/
build Proofs/QuicLowSReference
sha256sum -c expected-oleans.sha256 >/dev/null
lean -j2 -M 16000 --run "$repo/tests/runner/lean/CheckScoped.lean"   Proofs.QuicLowSReference Expected.QuicLowSReference   Quic.LowS.reference_correct Quic.LowS.ReferenceExpected > scope.log
sed -n '/^PASS/p' scope.log
leanchecker --fresh Proofs.QuicLowSReference > kernel.log
printf 'PASS fresh kernel replay of low-s reference\n'
lean -j2 -M 16000 --run "$repo/tests/lean/QuicLowSVectors.lean"

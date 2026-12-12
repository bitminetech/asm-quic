#!/usr/bin/env bash
# Rebuild the independently sealed low-s reference closure and check the theorem.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(cd -- "${1:?usage: replay_low_s_reference.sh EVIDENCE_ROOT LEAN_BIN [arm64|x86_64]}/trusted" && pwd)
profile=${3:-reference}
case "$profile" in
  reference) ;;
  arm64)
    suffix=ARM64
    external=put24-arm64-f237434
    isa_module=Arm64
    parts=(ARM64Steps ARM64Arithmetic ARM64Walk ARM64Control ARM64Memory ARM64)
    ;;
  x86_64)
    suffix=X86_64
    external=put24-x86-3a1ce9d
    isa_module=X86
    parts=(X86_64Fetch X86_64Steps X86_64Arithmetic X86_64Walk X86_64Memory X86_64Control X86_64)
    ;;
  *) printf 'Unsupported proof profile %s\n' "$profile" >&2; exit 2 ;;
esac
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
  lean -j2 -M 16000 --tstack=400000 -o "oleans/$module.olean" "lean/$module.lean"
}
for module in Reference/QuicLowS Requirements/QuicLowS Expected/QuicLowSReference; do
  build "$module"
done
if [[ $profile != reference ]]; then
  cp -a "$trusted/$external/oleans/$isa_module" oleans/
  for module in Proofs/Baseline Expected/QuicPut24Contract Expected/QuicLowSBaseline \
    "Models/QuicLowS$suffix" "Expected/QuicLowS${suffix}Baseline"; do
    build "$module"
  done
fi
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

test ! -e lean/Proofs/QuicLowSReference.lean
cp "$repo/lean/Proofs/QuicLowSReference.lean" lean/Proofs/
build Proofs/QuicLowSReference
sha256sum -c expected-oleans.sha256 >/dev/null
lean -j2 -M 16000 --run "$repo/tests/runner/lean/CheckScoped.lean" \
  Proofs.QuicLowSReference Expected.QuicLowSReference \
  Quic.LowS.reference_correct Quic.LowS.ReferenceExpected > scope.log
sed -n '/^PASS/p' scope.log
leanchecker --fresh Proofs.QuicLowSReference > kernel.log
printf 'PASS fresh kernel replay of low-s reference\n'
lean -j2 -M 16000 --run "$repo/tests/lean/QuicLowSVectors.lean"


if [[ $profile != reference ]]; then
  for part in Baseline Arithmetic Bytes "${parts[@]}"; do
    module="Proofs/QuicLowS$part"
    test ! -e "lean/$module.lean"
    cp "$repo/lean/$module.lean" "lean/$module.lean"
    build "$module"
  done
  sha256sum -c expected-oleans.sha256 >/dev/null
  printf 'PASS sealed expected artifacts unchanged\n'
  for os in linux windows macos; do
    lean -j2 -M 16000 --run "$repo/tests/runner/lean/CheckScoped.lean" \
      "Proofs.QuicLowS$suffix" "Expected.QuicLowS${suffix}Baseline" \
      "Quic.LowS.$suffix.${os}_equal" "Quic.LowS.$suffix.${os^}Expected" >> scope.log
  done
  sed -n "/^PASS.*$suffix/p" scope.log
  leanchecker --fresh "Proofs.QuicLowS$suffix" > "$profile-kernel.log"
  printf 'PASS fresh kernel replay of %s equalities\n' "$profile"
  cat > Image.lean <<LEAN
import Models.QuicLowS$suffix

def main (args : List String) : IO Unit :=
  IO.FS.writeBinFile args.head! ⟨Quic.LowS.$suffix.image.toArray⟩
LEAN
  lean --run Image.lean "$profile.bin"
  for os in linux windows macos; do
    cmp "$profile.bin" "$trusted/quic-low-s-images-4339225/$os-$profile.bin"
    printf 'PASS linked image %s-%s\n' "$os" "$profile"
  done
fi

#!/usr/bin/env bash
# Rebuild the candidate against independently sealed declarations.
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=${1:?usage: replay_conn_find_scoped.sh ISA EVIDENCE_ROOT LEAN_BIN}
trusted=$(cd -- "${2:?missing evidence root}/trusted" && pwd)
lean_bin=$(cd -- "${3:?missing Lean bin directory}" && pwd)
case "$isa" in
  x86_64)
    archive=x86
    digest=bf2417f6adcedf711178cecc02f5d3a903d63174e0f3ce5fed04621cc3158e46
    suffix=X86
    namespace=X86_64
    profiles=(linux:Linux windows:Windows macos:Macos)
    ;;
  arm64)
    archive=arm64
    digest=c59775641cc32eea2c2dd85b19be673613612a18f265217bc80d8a14a20d364f
    suffix=ARM64
    namespace=ARM64
    profiles=(linux:Linux windows:Windows macos:Macos)
    ;;
  riscv64)
    archive=rv
    digest=338ee35b8506115368a8e596e24b95264f3d7a3e4affafebaa44532bdececd59
    suffix=RV
    namespace=RISCV64
    profiles=(linux:Linux)
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

sealed="$trusted/conn-find-aligned-$archive-e945d2d/source.tar"
reference="$trusted/conn-find-reference-56609f0/source.tar"
printf '%s  %s\n' "$digest" "$sealed" \
  1073ea4c3d771f945325f980d2b72799fc24921a3dbd6a0dfaec1c9c67b47fd8 "$reference" | sha256sum -c
ethlib="$trusted/ethlib-c8ebfed"
ethlib_commit=c8ebfeda63e6603abb6e4db4531f2888bc6b49ec
test "$(git -C "$ethlib" rev-parse HEAD)" = "$ethlib_commit"

out=$(mktemp -d "${TMPDIR:-/tmp}/conn-find-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"
cd "$out"
mkdir -p expected expected-oleans candidate candidate-oleans
tar xf "$sealed" -C expected
for module in QuicConnAt QuicConnFind; do
    src="lean/Reference/$module.lean"
    tar xOf "$reference" "$src" | cmp - "expected/$src"
done
byteorder=EthLib/Base/ByteOrder.lean
git -C "$ethlib" show "$ethlib_commit:$byteorder" | cmp - "expected/lean/Imports/ethlib/$byteorder"

export PATH="$lean_bin:$PATH"
export LEAN_PATH="$out/expected-oleans:$trusted/put24-arm64-f237434/oleans:$trusted/put24-x86-3a1ce9d/oleans:$trusted/put24-riscv64-4d891dd/oleans"
lean --version
mkdir -p expected-oleans/EthLib/Base
timeout 180 lean --trust=0 -j2 -M 6000 --root=expected/lean/Imports/ethlib \
  -o expected-oleans/EthLib/Base/ByteOrder.olean "expected/lean/Imports/ethlib/$byteorder"

build() {
    python3 - "$@" <<'PY'
import os
import re
import subprocess
import sys
from pathlib import Path

source, output = map(Path, sys.argv[1:3])
roots = [Path(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)]
sysroot = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
roots.append(Path(sysroot) / "lib/lean")
seen = set()
imports = re.compile(r"^[ \t]*(?:(?:public|private)[ \t]+)?import[ \t]+([\w.]+)[ \t]*$", re.M)


def build(module):
    if module in seen:
        return
    seen.add(module)
    path = Path(*module.split("."))
    binary = path.with_suffix(".olean")
    local = source / path.with_suffix(".lean")
    if not local.is_file():
        if any((root / binary).is_file() for root in roots):
            return
        raise SystemExit(f"Missing module: {module}")
    for imported in imports.findall(local.read_text()):
        build(imported)
    target = output / binary
    target.parent.mkdir(parents=True, exist_ok=True)
    print(module, flush=True)
    subprocess.run(["timeout", "900", "lean", "--trust=0", "-j2", "-M", "6000",
                    "-s", "65536", f"--root={source}", "-o", target, local], check=True)


build(sys.argv[3])
PY
}
build expected/lean expected-oleans "Expected.QuicConnFind$suffix"
cp -R "$repo/lean" candidate/
find expected/lean -type f -name '*.lean' ! -path '*/Imports/*' -print0 |
while IFS= read -r -d '' source; do
    cmp "$source" "candidate/${source#expected/}"
    rm "candidate/${source#expected/}"
done
(cd expected-oleans && find . -type f -print0 | sort -z | xargs -0 sha256sum) > sealed-oleans.sha256

cp -a expected-oleans/. candidate-oleans/
export LEAN_PATH="$out/candidate-oleans:${LEAN_PATH#*:}"
build candidate/lean candidate-oleans "Proofs.QuicConnFind$suffix"
(cd expected-oleans && sha256sum -c ../sealed-oleans.sha256 >/dev/null)
(cd candidate-oleans && sha256sum -c ../sealed-oleans.sha256 >/dev/null)
printf 'PASS sealed expected artifacts unchanged\n'

cp "$repo/tests/runner/lean/CheckScoped.lean" .
for profile in "${profiles[@]}"; do
    timeout 180 lean --trust=0 -j2 -M 6000 --run CheckScoped.lean "Proofs.QuicConnFind$suffix" "Expected.QuicConnFind$suffix" \
      "Quic.ConnFind.$namespace.${profile%%:*}_equal" "Quic.ConnFind.$namespace.${profile#*:}Expected"
done
timeout 900 leanchecker --fresh "Proofs.QuicConnFind$suffix"
printf 'PASS fresh kernel replay %s\n' "$isa"

if [[ $isa == x86_64 ]]; then
    cp "$repo/tests/runner/lean/QuicConnFindVectors.lean" .
    timeout 180 lean --trust=0 -j2 -M 6000 --run QuicConnFindVectors.lean | tee reference-vectors.log
    sha256sum reference-vectors.log
fi

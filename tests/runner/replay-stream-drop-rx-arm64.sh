#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
  printf 'Usage: %s TRUSTED_DIR INTEGRATION_DIR LEAN_BIN_DIR\n' "$0" >&2
  exit 2
fi
trusted=$(cd "$1" && pwd)
integration=$(cd "$2" && pwd)
leanBin=$(cd "$3" && pwd)
root=$(git rev-parse --show-toplevel)
scratch=$(mktemp -d)
printf 'Fresh source replay directory %s\n' "$scratch"
git -C "$root" archive HEAD | tar -xf - -C "$scratch"
cd "$scratch"
export PATH="$leanBin:$PATH"
export LEAN_PATH="$PWD/oleans:$trusted/put24-arm64-f237434/oleans"
target=Proofs.QuicStreamDropRxARM64
expected=Expected.QuicStreamDropRxARM64
lean --version
reference="$trusted/stream-drop-rx-reference-3050f92/source.tar"
expectedBundle="$trusted/stream-drop-rx-expected-4aa4d99/source.tar"
overlay="$trusted/stream-drop-rx-callee-3050f92/source.tar"
expectedCallee="$trusted/heap-free-expected-b257286/source.tar"
runners="$trusted/artifacts-3050f92/runners.json"
wrapperAudit="$integration"/quic-stream-drop-rx-linked-3050f92.json
calleeAudit="$integration"/quic-heap-free-linked-3050f92.json
printf '%s  %s\n' e54614b662b346d7317b7b096a5fd0ad1631b66075da72f2934ca230c429ee74 "$reference" cefe7ab663d567d192222b8cfcb2d5a8a94ec3b7248f8c879c714dc67edf8926 "$expectedBundle" 3a1cb1b4b24dc8034ed2fe2929d391399106093ebf290a0f1aa2b4d0575d25da "$overlay" c0be0d92869d6b0a93a95f8a4fc7a736fa85c3aad9c98b73a0eba5b3a7b388b8 "$runners" 3e99b9549b82d7ea8d43fc7ffe4b63ce43c075ee1cfdb7609a9901d53d3d230c "$wrapperAudit" 0c36ca4267789e47aea905c4a75916dedf48b47bdc409de81e21d183687c5124 "$calleeAudit" | sha256sum -c
printf '%s  %s\n' 65514e5160e1fa4e07db82c54af4a6cc968564277fbad7f79e8a7bce20c3df37 "$expectedCallee" | sha256sum -c
mkdir -p reference expected original-callee overlay
tar -xf "$reference" -C reference
tar -xf "$expectedBundle" -C expected
tar -xf "$expectedCallee" -C original-callee
tar -xf "$overlay" -C overlay
for tree in reference expected original-callee; do
  while IFS= read -r file; do
    candidate="${file#"$tree/"}"
    if [[ $tree == original-callee && $candidate != lean/* ]]; then continue; fi
    if [[ -f "$candidate" ]]; then cmp "$file" "$candidate"; fi
  done < <(find "$tree" -type f | sort)
done
diff -u <(grep -E '^\.set (Q_SIZE|Q_HEAP|HB_|HEAP_)' original-callee/include/state.inc) <(grep -E '^\.set (Q_SIZE|Q_HEAP|HB_|HEAP_)' include/state.inc)
overlayPath=lean/Expected/QuicHeapFreeLinked.lean
printf '%s  %s\n' 1c9d2d7a6e4f5c1c33adee3cf0b5e8aeb9300009b4f3b051992958985b8f69e0 "overlay/$overlayPath" | sha256sum -c
cp "overlay/$overlayPath" "$overlayPath"
byteorder="$trusted/ethlib-c8ebfed/EthLib/Base/ByteOrder.lean"
cmp "$byteorder" expected/lean/Imports/ethlib/EthLib/Base/ByteOrder.lean
mkdir -p oleans/EthLib/Base
timeout 120 lean -M 6000 --root="$trusted/ethlib-c8ebfed" -o oleans/EthLib/Base/ByteOrder.olean "$byteorder"
python3 - "$target" > project-modules.txt <<'PY'
import re
import sys
from pathlib import Path

seen = set()

def add(module):
    if module in seen:
        return
    seen.add(module)
    stem = module.replace('.', '/')
    source = Path('lean', stem + '.lean')
    if source.is_file():
        for match in re.finditer(r'^(?:(?:public|private|meta) )?import\s+([^\s]+)', source.read_text(), re.MULTILINE):
            add(match.group(1))
        print(stem)

add(sys.argv[1])
PY
while read -r module; do
  mkdir -p "oleans/$(dirname "$module")"
  timeout 180 lean -M 6000 --root=lean -o "oleans/$module.olean" "lean/$module.lean"
  printf 'BUILT %s\n' "$module"
done < project-modules.txt
for profile in linux macos windows; do
  timeout 180 lean -M 6000 --run tests/runner/lean/CheckScoped.lean "$target" "$expected" \
    "Quic.StreamDropRx.ARM64.${profile}_equal" "Quic.StreamDropRx.ARM64.${profile^}Expected"
  timeout 180 lean -M 6000 --run tests/runner/lean/CheckScoped.lean Proofs.QuicHeapFreeARM64 Expected.QuicHeapFreeARM64 \
    "Quic.HeapFree.ARM64.${profile}_equal" "Quic.HeapFree.ARM64.${profile^}Expected"
done
timeout 240 leanchecker --fresh "$target"
timeout 120 lean -M 6000 --run tests/runner/lean/QuicStreamDropRxVectors.lean
timeout 120 lean -M 6000 --run tests/runner/lean/CheckStreamDropRxARM64Images.lean "$trusted" linux-arm64 macos-arm64 windows-arm64

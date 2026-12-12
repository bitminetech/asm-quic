#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 4 ]]; then
  echo "usage: $0 trusted-root linked-receipt lean-bin-dir evidence-root" >&2
  exit 2
fi
candidate=$(cd "$(dirname "$0")/../.." && pwd)
trusted=$(cd "$1" && pwd)
receipt=$(realpath "$2")
export PATH="$(cd "$3" && pwd):$PATH"
work=$(mktemp -d "$(cd "$4" && pwd)/arm64-fresh.XXXXXXXX")
echo "Evidence directory $work"
mkdir -p "$work"/oleans/{EthLib/Base,Expected,Proofs,Reference}

ref="$trusted/heap-alloc-reference-3d7f841/source.tar"
expected="$trusted/heap-alloc-expected-9276156/source.tar"
printf '%s  %s\n'   09a4be1823d58b452057bd1ed522d992497beaf519bbe8d96091c3a3b00fa0b5 "$ref"   64bad11f5d9500359b70269f82b2256518b9105114433f63f3545f9802afe414 "$expected" | sha256sum -c
tar -xf "$expected" -C "$work"
tar -xOf "$ref" lean/Reference/QuicHeapAlloc.lean | cmp - "$work/lean/Reference/QuicHeapAlloc.lean"

ethlib="$trusted/ethlib-c8ebfed"
export LEAN_PATH="$work/oleans:$trusted/put24-arm64-f237434/oleans"
cmp "$ethlib/EthLib/Base/ByteOrder.lean" "$work/lean/Imports/ethlib/EthLib/Base/ByteOrder.lean"
(
  cd "$ethlib"
  lean --trust=0 -DwarningAsError=true -o "$work/oleans/EthLib/Base/ByteOrder.olean" EthLib/Base/ByteOrder.lean
)

cd "$work/lean"
modules=(
  Proofs/Baseline Expected/QuicPut24Contract Reference/QuicHeapAlloc
  Proofs/QuicPut24Contract

  Expected/QuicHeapAllocContract Expected/QuicHeapAllocLinked Expected/QuicHeapAllocARM64
  Proofs/QuicHeapAllocReference Proofs/QuicHeapAllocRegion Proofs/QuicHeapAllocOutput
  Proofs/QuicHeapAllocPublic
)
for part in Fetch Effect Order Memory Entry Oversize Scan Select Scope Exhausted Failure Interaction Allocate Unlink Successor Bytes Take Split SplitLoop Finish Success Baseline; do
  modules+=("Proofs/QuicHeapAllocARM64$part")
done
for module in "${modules[@]}"; do
  if [[ "$module" == Proofs/QuicHeapAlloc* || "$module" == Proofs/QuicPut24Contract ]]; then
    cp "$candidate/lean/$module.lean" "$module.lean"
  fi
  lean --trust=0 -s 262144 -DwarningAsError=true -o "$work/oleans/$module.olean" "$module.lean"
  echo "PASS source $module"
done

provider=Proofs.QuicHeapAllocARM64Baseline
statement=Expected.QuicHeapAllocARM64
for os in linux:Linux macos:Macos windows:Windows; do
  lean --trust=0 --run "$candidate/tests/runner/lean/CheckScoped.lean"     "$provider" "$statement" "Quic.HeapAlloc.ARM64.${os%:*}_equal" "Quic.HeapAlloc.ARM64.${os#*:}Expected"
done
leanchecker --fresh "$provider"

cat > Image.lean <<'LEAN'
import Expected.QuicHeapAllocARM64
#eval IO.FS.writeBinFile "leaf.bin" ⟨Quic.HeapAlloc.ARM64.image.toArray⟩
#eval (do
  let profiles : List Quic.Put24.Contract.Profile := [.linuxArm, .macosArm, .windowsArm]
  for (profile, index) in profiles.zipIdx do
    for (edge, caller) in (Quic.HeapAlloc.Registered.edges profile).zipIdx do
      let base := s!"edge-{index}-{caller}"
      IO.FS.writeFile (base ++ ".addr") s!"{edge.linkedEntry.toNat} {edge.linkedCall.toNat}"
      IO.FS.writeBinFile (base ++ ".bin") ⟨edge.bytes.toArray⟩
      IO.FS.writeBinFile (base ++ ".next") ⟨edge.continuation.toArray⟩ : IO Unit)
LEAN
lean --trust=0 Image.lean
for os in linux macos windows; do
  cmp leaf.bin "$trusted/quic-heap-alloc-images-499aa35/$os-arm64.bin"
  printf 'PASS exact linked %s-arm64 leaf\n' "$os"
done

printf '%s  %s\n' a29ca753340e0f8e194183f3f3b5bd47345384c499a8529316905af1f02c9c0b "$receipt" | sha256sum -c
python3 - "$receipt" <<'PY'
import json
from pathlib import Path
import sys

with open(sys.argv[1], encoding="utf-8") as source:
    records = json.load(source)
for profile, os in enumerate(("linux", "macos", "windows")):
    name = f"{os}-arm64"
    record = records[name]
    assert record["nested"] == []
    assert len(record["calls"]) == 8
    assert len({edge["caller"] for edge in record["calls"]}) == 7
    assert record["image"] == Path("leaf.bin").read_bytes().hex()
    for index, edge in enumerate(record["calls"]):
        path = Path(f"edge-{profile}-{index}")
        entry, call = map(int, path.with_suffix(".addr").read_text().split())
        assert (entry, call) == (record["entry"], edge["site"])
        assert path.with_suffix(".bin").read_bytes().hex() == edge["bytes"]
        assert path.with_suffix(".next").read_bytes().hex() == edge["continuation"]
    print(f"PASS leaf and direct callers for {name}")
PY

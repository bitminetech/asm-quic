#!/usr/bin/env bash
# Replay the slot allocator with candidate-independent requirements and linked bytes.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(cd -- "$1" && pwd)
lean_bin=$(cd -- "$2" && pwd)
export PATH="$lean_bin:/usr/bin:/bin"
work=$(mktemp -d "${TMPDIR:-/tmp}/quic-alloc-slot-arm64.XXXXXXXX")
printf 'Evidence directory %s\n' "$work"
mkdir -p "$work"/oleans/{EthLib/Base,Expected,Models,Proofs,Reference}

ref="$trusted/alloc-slot-reference-7f282cc/source.tar"
expected="$trusted/alloc-slot-arm64-78b3470/source.tar"
printf '%s  %s\n' \
  668819cbd832c08e07faffb6e07633d68dacfb32e4aa63b2d6bcb0efe50a724a "$ref" \
  3ebe316a12d4cf7a3723327ceee35ca6d188a6c7fe7319abc89b99a7dd68e220 "$expected" \
  | sha256sum -c
tar -xf "$expected" -C "$work"
tar -xOf "$ref" lean/Reference/QuicAllocSlot.lean | cmp - "$work/lean/Reference/QuicAllocSlot.lean"

ethlib="$trusted/ethlib-c8ebfed"
export LEAN_PATH="$work/oleans:$trusted/put24-arm64-f237434/oleans"
(
  cd "$ethlib"
  "$lean_bin/lean" --trust=0 -o "$work/oleans/EthLib/Base/ByteOrder.olean" EthLib/Base/ByteOrder.lean
)

cd "$work/lean"
modules=(
  Proofs/Baseline Expected/QuicPut24Contract Reference/QuicAllocSlot
  Expected/QuicAllocSlotContract Expected/QuicAllocSlotLinked
  Models/QuicAllocSlotARM64 Expected/QuicAllocSlotARM64
  Proofs/QuicPut24Contract Proofs/QuicAllocSlotReference Proofs/QuicAllocSlotBounds
  Proofs/QuicAllocSlotARM64Fetch Proofs/QuicAllocSlotARM64Memory Proofs/QuicAllocSlotARM64Block
  Proofs/QuicAllocSlotARM64Read Proofs/QuicAllocSlotARM64Clear Proofs/QuicAllocSlotARM64Scan
  Proofs/QuicAllocSlotARM64Run Proofs/QuicAllocSlotARM64Bytes Proofs/QuicAllocSlotARM64Baseline
)
for module in "${modules[@]}"; do
  if [[ "$module" == Proofs/* && "$module" != Proofs/Baseline ]]; then
    cp "$repo/lean/$module.lean" "$module.lean"
  fi
  "$lean_bin/lean" --trust=0 -s 262144 -DwarningAsError=true \
    -o "$work/oleans/$module.olean" "$module.lean"
done

provider=Proofs.QuicAllocSlotARM64Baseline
statement=Expected.QuicAllocSlotARM64
for os in linux:Linux macos:Macos windows:Windows; do
  "$lean_bin/lean" --trust=0 --run "$repo/tests/runner/lean/CheckScoped.lean" \
    "$provider" "$statement" "Quic.AllocSlot.ARM64.${os%:*}_equal" "Quic.AllocSlot.ARM64.${os#*:}Expected"
done
"$lean_bin/leanchecker" --fresh "$provider"

cat > Image.lean <<'LEAN'
import Expected.QuicAllocSlotARM64
#eval IO.FS.writeBinFile "leaf.bin" ⟨Quic.AllocSlot.ARM64.image.toArray⟩
#eval (do
  let profiles : List Quic.Put24.Contract.Profile := [.linuxArm, .macosArm, .windowsArm]
  for (profile, index) in profiles.zipIdx do
    for (edge, caller) in (Quic.AllocSlot.Registered.edges profile).zipIdx do
      let base := s!"edge-{index}-{caller}"
      IO.FS.writeFile (base ++ ".addr") s!"{edge.linkedEntry.toNat} {edge.linkedCall.toNat}"
      IO.FS.writeBinFile (base ++ ".bin") ⟨edge.bytes.toArray⟩
      IO.FS.writeBinFile (base ++ ".next") ⟨edge.continuation.toArray⟩ : IO Unit)
LEAN
"$lean_bin/lean" --trust=0 Image.lean
for os in linux macos windows; do
  cmp leaf.bin "$trusted/quic-alloc-slot-images-da5cc23/$os-arm64.bin"
  printf 'PASS exact linked %s ARM64 leaf\n' "$os"
done

receipt="$trusted/../integration/quic-alloc-slot-linked-da5cc23.json"
printf '%s  %s\n' 45372e53069d94ffec9c60d412c573cfcb4d80a02040d83a23cce682f3c7c1d4 "$receipt" | sha256sum -c
python3 - "$receipt" <<'PY'
import json
from pathlib import Path
import sys

with open(sys.argv[1], encoding="utf-8") as source:
    records = json.load(source)
for arch, name in enumerate(("linux-arm64", "macos-arm64", "windows-arm64")):
    record = records[name]
    assert record["nested"] == []
    assert {edge["caller"] for edge in record["calls"]} == {"quic_conn_new", "quic_stream_new"}
    assert len(record["calls"]) == 2
    assert record["branches"] == [[12, 88], [20, 36], [32, 12], [68, 56]]
    assert record["image"] == Path("leaf.bin").read_bytes().hex()
    for index, edge in enumerate(record["calls"]):
        path = Path(f"edge-{arch}-{index}")
        entry, call = map(int, path.with_suffix(".addr").read_text().split())
        assert (entry, call) == (record["entry"], edge["site"])
        assert path.with_suffix(".bin").read_bytes().hex() == edge["bytes"]
        assert path.with_suffix(".next").read_bytes().hex() == edge["continuation"]
    print(f"PASS leaf control flow and direct callers for {name}")
PY

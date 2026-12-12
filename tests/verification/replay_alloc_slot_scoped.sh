#!/usr/bin/env bash
# Replay the slot allocator with candidate-independent requirements and linked bytes.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(cd -- "$1" && pwd)
lean_bin=$(cd -- "$2" && pwd)
export PATH="$lean_bin:/usr/bin:/bin"
arch=${3:-arm64}
operating_systems=(linux:Linux macos:Macos windows:Windows)
model_deps=()
isa_proofs=()
case "$arch" in
  arm64)
    architecture=ARM64
    model=ARM64
    statements=ARM64
    cache=put24-arm64-f237434
    sealed=alloc-slot-arm64-78b3470
    expected_sha=3ebe316a12d4cf7a3723327ceee35ca6d188a6c7fe7319abc89b99a7dd68e220
    proof_parts=(Fetch Memory Block Read Clear Scan Run Bytes Baseline)
    profiles='.linuxArm, .macosArm, .windowsArm'
    ;;
  x86_64)
    architecture=X86_64
    model=X86_64
    statements=X86
    cache=put24-x86-3a1ce9d
    sealed=alloc-slot-x86-78b3470
    expected_sha=85dd58f450bd661b322f4fe4bc6fe09025a92614b7fb4389cc03330a2d36ad49
    proof_parts=(Fetch Entry Branch Scan Header Clear Exit Read Loop Body Run Bytes Baseline)
    profiles='.linuxX86, .macosX86, .windowsX86'
    ;;
  riscv64)
    architecture=RISCV64
    model=RISCV64
    statements=RISCV64
    cache=put24-riscv64-4d891dd
    sealed=alloc-slot-rv-c7357c9
    expected_sha=79387f07c1ced305c7bec24158b0e186c78a6483b2dab73ac5d25abb1a22f71c
    proof_parts=(Fetch Scalar Memory Step Read Scan Header Clear Run Bytes Baseline)
    profiles='.linuxRV'
    operating_systems=(linux:Linux)
    model_deps=(Models/RISCV64LinuxRAM Models/RISCV64StableRAM)
    isa_proofs=(Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM)
    ;;
  *)
    printf 'Unsupported replay architecture %s\n' "$arch" >&2
    exit 1
    ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/quic-alloc-slot-$arch.XXXXXXXX")
printf 'Evidence directory %s\n' "$work"
mkdir -p "$work"/oleans/{EthLib/Base,Expected,Models,Proofs,Reference}

ref="$trusted/alloc-slot-reference-7f282cc/source.tar"
expected="$trusted/$sealed/source.tar"
printf '%s  %s\n' \
  668819cbd832c08e07faffb6e07633d68dacfb32e4aa63b2d6bcb0efe50a724a "$ref" \
  "$expected_sha" "$expected" \
  | sha256sum -c
tar -xf "$expected" -C "$work"
tar -xOf "$ref" lean/Reference/QuicAllocSlot.lean | cmp - "$work/lean/Reference/QuicAllocSlot.lean"

ethlib="$trusted/ethlib-c8ebfed"
export LEAN_PATH="$work/oleans:$trusted/$cache/oleans"
(
  cd "$ethlib"
  "$lean_bin/lean" --trust=0 -o "$work/oleans/EthLib/Base/ByteOrder.olean" EthLib/Base/ByteOrder.lean
)

cd "$work/lean"
modules=(
  Proofs/Baseline Expected/QuicPut24Contract Reference/QuicAllocSlot
  Expected/QuicAllocSlotContract Expected/QuicAllocSlotLinked
  "${model_deps[@]}" "Models/QuicAllocSlot$model" "Expected/QuicAllocSlot$statements"
  Proofs/QuicPut24Contract Proofs/QuicAllocSlotReference Proofs/QuicAllocSlotBounds
  "${isa_proofs[@]}"
)
for part in "${proof_parts[@]}"; do
  modules+=("Proofs/QuicAllocSlot$statements$part")
done
for module in "${modules[@]}"; do
  if [[ "$module" == Proofs/* && "$module" != Proofs/Baseline ]]; then
    cp "$repo/lean/$module.lean" "$module.lean"
  fi
  "$lean_bin/lean" --trust=0 -s 262144 -DwarningAsError=true \
    -o "$work/oleans/$module.olean" "$module.lean"
done

provider="Proofs.QuicAllocSlot${statements}Baseline"
statement="Expected.QuicAllocSlot$statements"
for os in "${operating_systems[@]}"; do
  "$lean_bin/lean" --trust=0 --run "$repo/tests/runner/lean/CheckScoped.lean" \
    "$provider" "$statement" "Quic.AllocSlot.$architecture.${os%:*}_equal" "Quic.AllocSlot.$architecture.${os#*:}Expected"
done
"$lean_bin/leanchecker" --fresh "$provider"

image="Quic.AllocSlot.$architecture.image"
if [[ "$arch" == riscv64 ]]; then
  image="(Quic.AllocSlot.$architecture.imageBytes.map UInt8.ofBitVec)"
fi
cat > Image.lean <<LEAN
import $statement
#eval IO.FS.writeBinFile "leaf.bin" ⟨$image.toArray⟩
#eval (do
  let profiles : List Quic.Put24.Contract.Profile := [$profiles]
  for (profile, index) in profiles.zipIdx do
    for (edge, caller) in (Quic.AllocSlot.Registered.edges profile).zipIdx do
      let base := s!"edge-{index}-{caller}"
      IO.FS.writeFile (base ++ ".addr") s!"{edge.linkedEntry.toNat} {edge.linkedCall.toNat}"
      IO.FS.writeBinFile (base ++ ".bin") ⟨edge.bytes.toArray⟩
      IO.FS.writeBinFile (base ++ ".next") ⟨edge.continuation.toArray⟩ : IO Unit)
LEAN
"$lean_bin/lean" --trust=0 Image.lean
for profile in "${operating_systems[@]}"; do
  os=${profile%:*}
  cmp leaf.bin "$trusted/quic-alloc-slot-images-da5cc23/$os-$arch.bin"
  printf 'PASS exact linked %s-%s leaf\n' "$os" "$arch"
done

receipt="$trusted/../integration/quic-alloc-slot-linked-da5cc23.json"
printf '%s  %s\n' 45372e53069d94ffec9c60d412c573cfcb4d80a02040d83a23cce682f3c7c1d4 "$receipt" | sha256sum -c
python3 - "$receipt" "$arch" <<'PY'
import json
from pathlib import Path
import sys

with open(sys.argv[1], encoding="utf-8") as source:
    records = json.load(source)
architecture = sys.argv[2]
branches = {
    "arm64": [[12, 88], [20, 36], [32, 12], [68, 56]],
    "x86_64": [[12, 72], [19, 29], [27, 9], [61, 45]],
    "riscv64": [[12, 92], [20, 36], [32, 12], [72, 56]],
}
systems = ("linux",) if architecture == "riscv64" else ("linux", "macos", "windows")
for profile, os in enumerate(systems):
    name = f"{os}-{architecture}"
    record = records[name]
    assert record["nested"] == []
    assert {edge["caller"] for edge in record["calls"]} == {"quic_conn_new", "quic_stream_new"}
    assert len(record["calls"]) == 2
    assert record["branches"] == branches[architecture]
    assert record["image"] == Path("leaf.bin").read_bytes().hex()
    for index, edge in enumerate(record["calls"]):
        path = Path(f"edge-{profile}-{index}")
        entry, call = map(int, path.with_suffix(".addr").read_text().split())
        assert (entry, call) == (record["entry"], edge["site"])
        assert path.with_suffix(".bin").read_bytes().hex() == edge["bytes"]
        assert path.with_suffix(".next").read_bytes().hex() == edge["continuation"]
    print(f"PASS leaf control flow and direct callers for {name}")
PY

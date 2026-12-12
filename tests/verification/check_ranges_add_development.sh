#!/usr/bin/env bash
# Rebuild the sealed expectations and check the production 8550794 images.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
isa=$1
trusted=$(cd -- "$2" && pwd)
lean_bin=$(cd -- "$3" && pwd)
export PATH="$lean_bin:/usr/bin:/bin"
work=$(mktemp -d "${TMPDIR:-/tmp}/ranges-add-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$work"
mkdir -p "$work"/oleans/{Expected,Models,Proofs,Reference,EthLib/Base}

case "$isa" in
  arm64)
    suffix=ARM64
    digest=6a9a7f8a06c229c0b8713f128066000b0f652d6b804a587d440a7c0209cfa16a
    cache=put24-arm64-f237434
    profiles=(linux windows macos)
    target_modules=()
    proofs=(
      QuicRangesAddBaseline
      QuicRangesAddARM64Bytes QuicRangesAddARM64Admission QuicRangesAddARM64Fetch
      QuicRangesAddARM64Append QuicRangesAddARM64FullAck QuicRangesAddARM64Insert
      QuicRangesAddARM64Invalid QuicRangesAddARM64Loss QuicRangesAddARM64Overlap
      QuicRangesAddARM64Run QuicRangesAddARM64Permissions QuicRangesAddARM64Alignment
      QuicRangesAddARM64PublicBytes QuicRangesAddARM64Public
    )
    audit=(ARM64.words_decode ARM64.fetched_ordinary ARM64.exit_success ARM64.exit_invalid ARM64.exit_no_room ARM64.unsupported_capacity_return ARM64.scan_skip ARM64.scan_exhausted ARM64.scan_candidate ARM64.scan_skip_prefix ARM64.test_candidate ARM64.reject_full_ack ARM64.readWord_machine ARM64.requestAt_machine ARM64.entryAt_machine ARM64.count_machine ARM64.active_machine ARM64.write64_machine ARM64.write8_machine ARM64.final_stores_bytes ARM64.finalize_success ARM64.code_apart_of_loans ARM64.finalize_in_loan ARM64.append_without_shift ARM64.append_from_scan_end ARM64.registered_execution ARM64.registered_trace_safe ARM64.registered_public_reads ARM64.registered_paired ARM64.linux_equal ARM64.windows_equal ARM64.macos_equal)
    ;;
  x86_64)
    suffix=X86_64
    digest=550ec529a41756072f06a7c768be6c7804e15306e8dbc57a7d48bb5afb131bf6
    cache=put24-x86-3a1ce9d
    profiles=(linux windows macos)
    target_modules=()
    proofs=(
      QuicRangesAddBaseline
      QuicRangesAddX86Bytes QuicRangesAddX86Fetch QuicRangesAddX86PublicBytes QuicRangesAddX86Data
      QuicRangesAddX86TraceSafety QuicRangesAddX86Invalid QuicRangesAddX86FullAck QuicRangesAddX86Append
      QuicRangesAddX86Insert QuicRangesAddX86Coalesce QuicRangesAddX86Overlap QuicRangesAddX86Loss
      QuicRangesAddX86Run QuicRangesAddX86InvalidTrace QuicRangesAddX86TailSafety QuicRangesAddX86Equal
    )
    audit=(X86_64.image_decodes X86_64.fetched_return X86_64.fetched_rejection X86_64.unsupported_capacity_return X86_64.validation_entry X86_64.scan_entry X86_64.scan_prefix X86_64.scan_stop X86_64.classify_candidate X86_64.registered_invalid X86_64.registered_full_ack X86_64.append_without_shift X86_64.finalize_success X86_64.readWord_machine X86_64.requestAt_machine X86_64.entryAt_machine X86_64.count_machine X86_64.active_machine X86_64.writeWord_machine X86_64.registered_execution X86_64.registered_fetch_safe X86_64.registered_canonical X86_64.registered_paired X86_64.linux_equal X86_64.windows_equal X86_64.macos_equal)
    ;;
  riscv64)
    suffix=RISCV64
    digest=ed3e602ab7a51a9b7b90f30351dc2b036a06e646aecd3ce1bdb904a07881bfde
    cache=put24-riscv64-4d891dd
    profiles=(linux)
    target_modules=(Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM)
    proofs=(RISCV64LinuxRAM QuicRangesAddRISCV64Fetch)
    audit=(RISCV64.transition_deterministic RISCV64.image_bound RISCV64.fetch_encoded RISCV64.encoded_status_returns RISCV64.fetched_status RISCV64.fetched_return)
    ;;
  *)
    printf 'Usage: %s {arm64|x86_64|riscv64} TRUSTED_ROOT LEAN_BIN\n' "$0" >&2
    exit 2
    ;;
esac

sealed="$trusted/ranges-add-$isa-c71819d/source.tar"
printf '%s  %s\n' "$digest" "$sealed" | sha256sum -c
tar -xf "$sealed" -C "$work"
export LEAN_PATH="$work/oleans:$trusted/$cache/oleans"
cd "$work/lean"

ethlib="$trusted/ethlib-c8ebfed"
cmp "$ethlib/EthLib/Base/ByteOrder.lean" Imports/ethlib/EthLib/Base/ByteOrder.lean
(cd "$ethlib" && lean --trust=0 -o "$work/oleans/EthLib/Base/ByteOrder.olean" EthLib/Base/ByteOrder.lean)

for module in Proofs/Baseline Reference/QuicRangesRemove Reference/QuicCrxTouches Reference/QuicRangesAdd \
    Expected/QuicPut24Contract Expected/QuicCrxTouches Expected/QuicCrxTouchesBaseline \
    Expected/QuicRangesAddBaseline Expected/QuicRangesAddImages "${target_modules[@]}" \
    "Models/QuicRangesAdd$suffix" "Expected/QuicRangesAdd$suffix"; do
  lean --trust=0 -s 262144 -o "$work/oleans/$module.olean" "$module.lean"
done

cat > Image.lean <<LEAN
import Expected.QuicRangesAdd$suffix
#eval IO.FS.writeBinFile "leaf.bin" ⟨Quic.RangesAdd.$suffix.image.toArray⟩
LEAN
lean --trust=0 Image.lean
for os in "${profiles[@]}"; do
  basename="$os-$isa"
  if [[ "$isa" == riscv64 ]]; then basename="$basename-fetch"; fi
  cmp leaf.bin "$trusted/quic-ranges-add-images-8550794/$basename.bin"
  printf 'PASS exact linked %s %s image\n' "$os" "$isa"
done

cat > Edges.lean <<'LEAN'
import Expected.QuicRangesAddImages

open Quic.Put24.Contract (Profile)
open Quic.RangesAdd.Registered (linkedEntry linkedEdges)

def format (name : String) (profile : Profile) : String :=
  String.intercalate "\n" ((linkedEdges profile).map fun edge =>
    s!"{name}:{(linkedEntry profile).toNat}:{edge.address.toNat}:{repr (edge.call.map UInt8.toNat)}:{repr (edge.continuation.map UInt8.toNat)}")
#eval IO.FS.writeFile "edges.txt" (String.intercalate "\n" [
  format "linux-arm64" .linuxArm, format "macos-arm64" .macosArm, format "windows-arm64" .windowsArm,
  format "linux-x86_64" .linuxX86, format "macos-x86_64" .macosX86, format "windows-x86_64" .windowsX86,
  format "linux-riscv64" .linuxRV])
LEAN
lean --trust=0 Edges.lean
receipt="$trusted/../integration/quic-ranges-add-linked-8550794.json"
printf '%s  %s\n' 4ab8b6d051d8c354cf64b1baa70ce88a327910ee3128e95baeced41fe7294d93 "$receipt" | sha256sum -c
python3 - "$receipt" <<'PYTHON'
import json
import sys

def signed(value, width):
    return value - (1 << width) if value & (1 << (width - 1)) else value

def target(profile, site, code):
    if profile.endswith("-x86_64"):
        assert len(code) == 5 and code[0] == 0xe8
        return site + 5 + int.from_bytes(code[1:], "little", signed=True)
    insn = int.from_bytes(code, "little")
    assert len(code) == 4
    if profile.endswith("-arm64"):
        assert insn >> 26 == 0b100101
        return site + 4 * signed(insn & ((1 << 26) - 1), 26)
    assert insn & 0xfff == 0xef
    immediate = (((insn >> 31) & 1) << 20) | (((insn >> 12) & 255) << 12) | \
        (((insn >> 20) & 1) << 11) | (((insn >> 21) & 1023) << 1)
    return site + signed(immediate, 21)

with open(sys.argv[1]) as receipt:
    linked = json.load(receipt)
expected_callers = {"quic_stream_acked", "quic_stream_lost", "quic_on_crypto"}
seen = set()
for row in open("edges.txt"):
    profile, entry, site, encoded, continuation = row.split(":")
    entry, site = int(entry), int(site)
    code = bytes(json.loads(encoded))
    saved = bytes(json.loads(continuation))
    leaf = linked[profile]
    assert leaf["entry"] == entry and not leaf["nested"]
    assert len(leaf["calls"]) == 4 and {row["caller"] for row in leaf["calls"]} == expected_callers
    assert sum(row["caller"] == "quic_stream_acked" for row in leaf["calls"]) == 2
    call, = [item for item in leaf["calls"] if item["site"] == site]
    assert code == bytes.fromhex(call["bytes"])
    assert saved == bytes.fromhex(call["continuation"])
    assert target(profile, site, code) == entry
    seen.add((profile, site))
assert seen == {(profile, item["site"]) for profile, leaf in linked.items() for item in leaf["calls"]}
print("PASS all 28 recorded caller edges and continuations")
PYTHON

checked=(QuicRangesAddByteOrder QuicRangesAddReference QuicRangesAddOrder QuicRangesAddDeterministic "${proofs[@]}")
for module in "${checked[@]}"; do
  cp "$repo/lean/Proofs/$module.lean" "Proofs/$module.lean"
  lean --trust=0 -s 262144 -o "$work/oleans/Proofs/$module.olean" "Proofs/$module.lean"

done

{
  printf 'import Expected.QuicRangesAdd%s\n' "$suffix"
  printf 'import Proofs.%s\n' "${checked[@]}"
  printf '#print axioms Quic.RangesAdd.%s\n' plan_sound reference_rollback reference_frame \
    exactSplice_ordered lossSplice_ordered plan_approved_ordered \
    Registered.prefix_of_complete Registered.complete_unique littleEndian64 littleEndian_byte "${audit[@]}"
} > Audit.lean
lean --trust=0 -s 262144 -o "$work/oleans/Audit.olean" Audit.lean | tee "$work/axioms.txt"
python3 - "$work/axioms.txt" <<'PYTHON'
import re
import sys

allowed = {"propext", "Quot.sound", "Classical.choice"}
audit = open(sys.argv[1]).read()
matches = re.findall(r"depends on axioms: \[([^]]*)\]", audit)
assert matches
for match in matches:
    axioms = {item.strip() for item in match.split(",") if item.strip()}
    if axioms - allowed:
        raise SystemExit("Unexpected axioms: " + ", ".join(sorted(axioms - allowed)))
PYTHON
if [[ "$isa" == arm64 || "$isa" == x86_64 ]]; then
  case "$isa" in
    arm64) candidate=QuicRangesAddARM64Public ;;
    x86_64) candidate=QuicRangesAddX86Equal ;;
  esac
  checker="$trusted/put24-arm64-f237434/verifier/tests/runner/lean/CheckScoped.lean"
  cmp "$repo/tests/runner/lean/CheckScoped.lean" "$checker"
  for registration in linux:Linux windows:Windows macos:Macos; do
    lean --trust=0 -s 262144 --run "$checker" \
      "Proofs.$candidate" "Expected.QuicRangesAdd$suffix" \
      "Quic.RangesAdd.$suffix.${registration%:*}_equal" \
      "Quic.RangesAdd.$suffix.${registration#*:}Expected"
  done
fi
leanchecker --fresh Audit
printf 'PASS fresh kernel replay of expected definitions and candidate proofs\n'

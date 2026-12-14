"""Check the registered idle-reset image, incoming callers and actual nested PTO image."""

import argparse
import ast
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from check_linked_leaf import require
from check_pto_period_baseline_linked import check as check_pto
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "runner"))
from check_rd24_linked import direct_target, encoded_bytes  # noqa: E402

CALLERS = Counter(("quic_accept", "quic_packet_in", "quic_packet_finish", "quic_on_dial"))
TARGETS = {
    "linux-x86_64", "macos-x86_64", "windows-x86_64",
    "linux-arm64", "macos-arm64", "windows-arm64", "linux-riscv64",
}
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}


def digest_file(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()



def disassemble(objdump, path, isa, base, leaf, image):
    lines = subprocess.check_output([objdump, "-d", path], text=True).splitlines()
    caller = ""
    entries, incoming, calls, body = [], [], [], bytearray()
    insns = {}
    for line in lines:
        if label := LABEL.fullmatch(line):
            caller = label[2]
            if caller == "quic_idle_reset":
                entries.append(int(label[1], 16))
            continue
        if not (decoded := INSTRUCTION.fullmatch(line)):
            continue
        pc, raw, asm = int(decoded[1], 16), decoded[2].strip(), decoded[3].strip()
        raw = bytes.fromhex(raw) if " " in raw else encoded_bytes(raw, isa)
        insns[pc] = raw
        mnemonic, _, operands = asm.partition("\t")
        immediate = TARGET_ADDRESS.search(operands) if BRANCHES[isa].fullmatch(mnemonic) else None
        target = int(immediate[1], 16) if immediate else None
        if base <= pc < base + len(image):
            require(pc == base + len(body), f"disassembly gap at {pc:#x}")
            body.extend(raw)
            if mnemonic == CALL[isa]:
                require(target == direct_target(isa, pc, raw) == leaf, "unexpected nested target")
                calls.append((pc, raw))
            elif BRANCHES[isa].fullmatch(mnemonic):
                require(target is not None and base <= target < base + len(image), "branch leaves image")
        elif target is not None and base <= target < base + len(image):
            require(mnemonic == CALL[isa] and target == direct_target(isa, pc, raw) == base,
                    "unexpected direct edge into idle reset")
            incoming.append((caller, pc, raw))
    require(entries == [base] and body == image, "idle-reset symbol or bytes differ")
    require(Counter(caller for caller, _, _ in incoming) == CALLERS, "idle-reset caller roster differs")
    require(len(calls) == 1, "expected one optional PTO call")
    return sorted(incoming, key=lambda edge: edge[1]), calls[0], insns


def check(objdump, path, target, registration, leaf_path):
    base, leaf, resume, sites, encoded = registration
    os_name, isa = target.split("-")
    image = bytes(encoded)
    incoming, (call_pc, call_bytes), insns = disassemble(objdump, path, isa, base, leaf, image)
    require(call_pc + len(call_bytes) == resume, "nested continuation differs")
    actual = [(pc - base, list(raw), list(insns[pc + len(raw)])) for _, pc, raw in incoming]
    require(actual == sites, "incoming call or continuation differs")
    data = path.read_bytes()
    if os_name == "linux":
        regions, relocations = elf_ranges(data, isa)
    elif os_name == "windows":
        regions, relocations = pe_ranges(data)
    else:
        regions, relocations = macho_ranges(data, objdump, path)
    protected = [(base, image), (call_pc, call_bytes), (resume, insns[resume])]
    for _, pc, raw in incoming:
        protected.extend([(pc, raw), (pc + len(raw), insns[pc + len(raw)])])
    page = 16384 if target == "macos-arm64" else 4096
    check_ranges(data, regions, relocations, protected, page)
    padding = bytes.fromhex("1300") if isa == "riscv64" else b""
    pto = check_pto(objdump, path, target, leaf_path.read_bytes(), digest_file(leaf_path), padding)
    nested = [edge for edge in pto["calls"] if edge["caller"] == "quic_idle_reset"]
    require(int(pto["entry"], 16) == leaf and len(nested) == 1
            and int(nested[0]["site"], 16) == call_pc and int(nested[0]["continuation"], 16) == resume,
            "PTO registration disagrees with idle-reset binding")
    return {"target": target, "entry": hex(base), "image_bytes": len(image),
            "callers": [caller for caller, _, _ in incoming], "nested": nested[0],
            "calls": [{"caller": caller, "site": hex(pc), "bytes": raw.hex(),
                       "continuation": hex(pc + len(raw)), "continuation_bytes": insns[pc + len(raw)].hex()}
                      for caller, pc, raw in incoming],
            "pto_entry": hex(leaf), "pto_image_sha256": digest_file(leaf_path)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--objdump", required=True, type=Path)
    parser.add_argument("--artifact-root", required=True, type=Path)
    parser.add_argument("--runners", required=True, type=Path)
    parser.add_argument("--registration", required=True, type=Path)
    parser.add_argument("--pto-images", required=True, type=Path)
    args = parser.parse_args()
    manifest = json.loads(args.runners.read_text())
    require(set(manifest["artifacts"]) == TARGETS, "runner profile roster differs")
    for target in sorted(TARGETS):
        record = manifest["artifacts"][target]
        binary = args.artifact_root / record["path"]
        require(binary.stat().st_size == record["size"] and digest_file(binary) == record["sha256"],
                f"runner integrity check failed for {target}")
        raw = ast.literal_eval((args.registration / f"{target}.txt").read_text())
        leaf = args.pto_images / f"{target.split('-')[1]}.bin"
        print(json.dumps(check(args.objdump, binary, target, raw, leaf), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()

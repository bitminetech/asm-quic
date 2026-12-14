#!/usr/bin/env python3
"""Check quic_space's exact bytes and all direct calls in seven linked runners."""

import argparse
from contextlib import redirect_stdout
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from check_linked_leaf import macho, module, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS

RUNNER = Path(__file__).resolve().parents[1] / "runner"
sys.path.insert(0, str(RUNNER))
from check_rd24_linked import direct_target, encoded_bytes  # noqa: E402

SYMBOL = "quic_space"
IMAGES = {
    "x86_64": ("741061f8ec4ae326d053ba44b8835a33b372a9244920664384fc85a99612df8b",
               [0, 3, 10, 16, 19, 21], 22),
    "arm64": ("bf14eb98a752c50cbb6cbe6a8cfbbf7a4498045a4dff142f410ff5c40bb1753a",
              list(range(0, 28, 4)), 28),
    "riscv64": ("978da4a4c86dbf83a607976f1c1c837f34d53fb1cc6cfe817ccd446e6bff462f",
                [0, 2, 6, 10, 14, 16, 18], 20),
}
MODELS = {
    "x86_64": ("X86", "X86_64", "linuxX86"),
    "arm64": ("ARM64", "ARM64", "linuxArm"),
    "riscv64": ("RV", "RISCV64", "linuxRV"),
}
CURRENT_CALLERS = {
    "quic_discard_space": 1, "quic_record_sent": 1, "quic_record_gone": 1,
    "quic_drop_space_records": 1, "quic_ref_lost": 1, "quic_on_ack": 2,
    "quic_detect_loss": 1, "quic_set_loss_timer": 2, "quic_on_loss_timer": 4,
    "quic_on_retry": 1, "quic_packet_in": 1,
    "quic_frame_ack": 1, "quic_on_crypto": 1, "quic_datagram": 1,
    "quic_packet_finish": 1, "quic_packet_build": 1, "quic_frames_out": 2,
}
# Original roster retained for replay of the sealed historical build.
CALLERS = {
    "quic_discard_space": 1, "quic_record_sent": 1, "quic_record_gone": 1,
    "quic_drop_space_records": 1, "quic_ref_lost": 1, "quic_on_ack": 1,
    "quic_detect_loss": 1, "quic_set_loss_timer": 2, "quic_on_loss_timer": 4,
    "quic_crypto_unacked": 1, "quic_on_retry": 1, "quic_packet_in": 1,
    "quic_frame_ack": 1, "quic_on_crypto": 1, "quic_datagram": 1,
    "quic_packet_finish": 1, "quic_packet_build": 1, "quic_frames_out": 2,
}
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}
PROFILE = {
    "linux-x86_64": "linuxX86", "windows-x86_64": "windowsX86", "macos-x86_64": "macosX86",
    "linux-arm64": "linuxArm", "windows-arm64": "windowsArm", "macos-arm64": "macosArm",
    "linux-riscv64": "linuxRV",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check(objdump, artifact, target, image_path, *, callers=CALLERS):
    os_name, isa = target.split("-")
    expected_digest, expected_sites, size = IMAGES[isa]
    image = image_path.read_bytes()
    require(len(image) == size and digest(image) == expected_digest, "unexpected sealed symbol image")
    code = subprocess.check_output([objdump, "-d", artifact], text=True).splitlines()
    entries = [int(m[1], 16) for line in code if (m := LABEL.fullmatch(line)) and m[2] == SYMBOL]
    require(len(entries) == 1, "expected one quic_space entry")
    entry = entries[0]
    require(isa == "x86_64" or entry % 4 == 0, "misaligned leaf entry")
    instructions, edges, actual_sites = {}, [], []
    caller = ""
    for line in code:
        if label := LABEL.fullmatch(line):
            caller = label[2]
        if not (insn := INSTRUCTION.fullmatch(line)):
            continue
        pc, encoding, asm = int(insn[1], 16), insn[2].strip(), insn[3].strip()
        raw = bytes.fromhex(encoding) if " " in encoding else encoded_bytes(encoding, isa)
        instructions[pc] = raw
        if entry <= pc < entry + size:
            actual_sites.append(pc - entry)
        mnemonic, _, operand = asm.partition("\t")
        branch = TARGET_ADDRESS.search(operand) if BRANCHES[isa].fullmatch(mnemonic) else None
        if branch and entry <= int(branch[1], 16) < entry + size:
            require(mnemonic == CALL[isa] and int(branch[1], 16) == direct_target(isa, pc, raw) == entry,
                    f"unexpected edge into quic_space at {pc:#x}")
            edges.append((caller, pc, raw))
    require(actual_sites == expected_sites, "unexpected instruction offsets")
    require(b"".join(instructions[entry + off] for off in actual_sites) == image, "disassembled bytes differ")
    require([caller for caller, _, _ in edges] == [caller for caller, n in callers.items() for _ in range(n)],
            "unexpected direct call roster")
    calls = []
    protected = [(entry, image)]
    for caller, pc, raw in edges:
        resume = pc + len(raw)
        resumed = instructions[resume]
        require(resume + len(resumed) <= entry or pc >= entry + size, "overlapping call")
        protected.extend([(pc, raw), (resume, resumed)])
        calls.append({"caller": caller, "offset": pc - entry, "bytes": raw.hex(), "continuation": resumed.hex()})

    data = artifact.read_bytes()
    page = 16384 if target == "macos-arm64" else 4096
    if os_name == "linux":
        elf = module(RUNNER / "check_put16_arm64_image.py", "space_elf")
        elf.check(artifact, image_path, expected_digest, SYMBOL, size, 0, size,
                  {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa])
        regions, relocations = elf_ranges(data, isa)
    elif os_name == "windows":
        pe = module(RUNNER / "check_put16_arm64_pe.py", "space_pe")
        pe.check_image(artifact, image_path, expected_digest, SYMBOL, {"x86_64": 0x8664, "arm64": 0xaa64}[isa])
        regions, relocations = pe_ranges(data)
    else:
        info = macho(artifact, image, SYMBOL, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "Mach-O symbol differs from disassembler")
        regions, relocations = macho_ranges(data, objdump, artifact)
    check_ranges(data, regions, relocations, protected, page)
    return {"entry": entry, "image": image.hex(), "calls": calls}


def lean_bytes(hexadecimal):
    return "[" + ", ".join(f"0x{x:02x}" for x in bytes.fromhex(hexadecimal)) + "]"


def lean_binding(placements):
    lines = ["import Expected.QuicSpaceImages", "", "open Quic.Space.Registered", ""]
    for target, registration in placements.items():
        profile = f".{PROFILE[target]}"
        entry = registration["entry"]
        image = lean_bytes(registration["image"])
        lines.extend([
            f"example : linkedEntry {profile} = {entry:#x} := by decide +kernel",
            f"example : image {profile} = {image} := by decide +kernel",
            f"example : (incoming {profile}).map (fun s => (s.offset, s.call, s.continuation)) = [",
        ])
        rows = []
        for site in registration["calls"]:
            offset = site["offset"]
            raw = lean_bytes(site["bytes"])
            continuation = lean_bytes(site["continuation"])
            rows.append(f"  ({offset:#x}, {raw}, {continuation})")
        lines.extend([",\n".join(rows), "] := by decide +kernel", ""])
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("root", type=Path)
    ap.add_argument("objdump", type=Path)
    ap.add_argument("--lean-binding", type=Path,
                    help="emit statements comparing measured bytes with the registered Lean placements")
    args = ap.parse_args()
    trusted = args.root / "trusted"
    manifest = (trusted / "artifacts-47b5969" / "runners.json").read_bytes()
    require(digest(manifest) == "5666039649970fc9264d1d66b3b736940f4b3e7a62e7ad4c46490fe38a2e7150",
            "unexpected development runner manifest")
    metadata = json.loads(manifest)
    require(digest(args.objdump.read_bytes()) == metadata["tools"]["llvm-objdump"], "wrong LLVM objdump")
    placements = {}
    for target, info in metadata["artifacts"].items():
        artifact = args.root / info["path"]
        data = artifact.read_bytes()
        require(len(data) == info["size"] and digest(data) == info["sha256"], f"wrong artifact for {target}")
        isa = target.split("-", 1)[1]
        with redirect_stdout(sys.stderr):
            placements[target] = check(args.objdump, artifact, target, trusted / "space-images-47b5969" / f"{isa}.bin")
    require(placements.keys() == PROFILE.keys(), "incomplete linked profile roster")
    if args.lean_binding:
        args.lean_binding.write_text(lean_binding(placements))
    print(json.dumps(placements, indent=2))


if __name__ == "__main__":
    main()

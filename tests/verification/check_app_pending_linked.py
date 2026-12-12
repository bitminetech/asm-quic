"""Compare linked app-pending bodies and both caller adapters."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from check_linked_leaf import require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "runner"))
from check_rd24_linked import FORMATS, direct_target, encoded_bytes  # noqa: E402

SYMBOL = "quic_app_pending"
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}
RETURN = {"x86_64": "retq", "arm64": "ret", "riscv64": "ret"}
BEFORE = {
    "quic_conn_output": {
        "x86_64": "48c7442428010000004c89ff488d742420488d542428488d4c2430",
        "arm64": "290080d2e90700f9e0031baae1030091e2230091e3430091",
        "riscv64": "854296fc66858c18b0181401",
    },
    "quic_frames_out": {
        "x86_64": "4889de4c29fe488974242048c7442428000000004c89ff488d742420488d542428488d4c2430",
        "arm64": "69021bcbe97f00a9e0031baae1030091e2230091e3430091",
        "riscv64": "b382944196f882fc66858c18b0181401",
    },
}
AFTER = {
    "quic_conn_output": {
        "x86_64": ("48837c243000", "jne"),
        "arm64": ("e90b40f9", "cbnz"),
        "riscv64": ("8a62", "bnez"),
    },
    "quic_frames_out": {
        "x86_64": ("48837c243000", "je"),
        "arm64": ("e00b40f9", "cbz"),
        "riscv64": ("0a65", "beqz"),
    },
}


def image_at(instructions, start, length):
    cursor = start
    area = bytearray()
    while cursor < start + length:
        require(cursor in instructions, f"missing instruction at {cursor:#x}")
        raw, _, _, _ = instructions[cursor]
        area.extend(raw)
        cursor += len(raw)
    require(cursor == start + length, "byte range ended inside an instruction")
    return bytes(area)


def parsed(text, isa):
    instructions, symbols = {}, {}
    caller = ""
    for line in text.splitlines():
        if label := LABEL.fullmatch(line):
            if not label[2].startswith(".L"):
                caller = label[2]
                require(caller not in symbols or caller != SYMBOL, "duplicate helper symbol")
                symbols[caller] = int(label[1], 16)
        elif inst := INSTRUCTION.fullmatch(line):
            pc = int(inst[1], 16)
            encoding = inst[2].strip()
            raw = bytes.fromhex(encoding) if " " in encoding else encoded_bytes(encoding, isa)
            mnemonic, _, operands = inst[3].strip().partition("\t")
            target = TARGET_ADDRESS.search(operands) if BRANCHES[isa].fullmatch(mnemonic) else None
            instructions[pc] = raw, mnemonic, int(target[1], 16) if target else None, caller
    return instructions, symbols


def check(objdump, artifact, profile, seal):
    os_name, isa = profile.split("-")
    text = subprocess.check_output([objdump, "-d", str(artifact)], text=True)
    require(f"file format {FORMATS[profile]}\n" in text, "unexpected artifact format")
    instructions, symbols = parsed(text, isa)
    entry = symbols[SYMBOL]
    require(isa == "x86_64" or entry % 4 == 0, "unaligned helper entry")
    require(image_at(instructions, entry, len(seal)) == seal, "helper differs from model bytes")

    incoming = []
    body_end = entry + len(seal) - (2 if isa == "riscv64" else 0)
    for pc, (raw, mnemonic, target, caller) in instructions.items():
        in_helper = entry <= pc < body_end
        if in_helper and BRANCHES[isa].fullmatch(mnemonic):
            require(mnemonic != CALL[isa] and target is not None and
                    entry <= target < body_end and target in instructions,
                    f"unmodeled branch in helper at {pc:#x}")
        elif in_helper:
            require(mnemonic not in ("call", "blr", "br", "jalr", "<unknown>"),
                    f"indirect transfer or unknown instruction at {pc:#x}")
        if not in_helper and target is not None and entry <= target < entry + len(seal):
            require(mnemonic == CALL[isa] and direct_target(isa, pc, raw) == entry == target,
                    f"invalid direct entry at {pc:#x}")
            incoming.append((pc, raw, caller))
    require(sum(mnemonic == RETURN[isa] for pc, (_, mnemonic, _, _) in instructions.items()
                if entry <= pc < body_end) == 2, "unexpected helper return instructions")
    require(sorted(caller for _, _, caller in incoming) == sorted(BEFORE),
            "unexpected incoming direct call roster")
    calls = {}
    checked_ranges = [(entry, seal)]
    for pc, call, caller in incoming:
        before = bytes.fromhex(BEFORE[caller][isa])
        after_hex, condition = AFTER[caller][isa]
        after = bytes.fromhex(after_hex)
        start, resume = pc - len(before), pc + len(call)
        require(image_at(instructions, start, len(before)) == before,
                f"unexpected pointer adapter for {caller}")
        require(image_at(instructions, resume, len(after)) == after,
                f"unexpected Boolean check for {caller}")
        branch_bytes, mnemonic, target, _ = instructions[resume + len(after)]
        require(mnemonic == condition and target is not None and
                instructions[target][3] == caller, f"unexpected Boolean branch for {caller}")
        checked_ranges.append((start, before + call + after + branch_bytes))
        calls[caller] = hex(pc)

    data = artifact.read_bytes()
    if os_name == "linux":
        regions, relocs = elf_ranges(data, isa)
    elif os_name == "windows":
        regions, relocs = pe_ranges(data)
    else:
        regions, relocs = macho_ranges(data, objdump, artifact)
    page_size = 16384 if profile == "macos-arm64" else 4096
    check_ranges(data, regions, relocs, checked_ranges, page_size)
    return {"entry": hex(entry), "body_sha256": digest(seal),
            "artifact_sha256": digest(data), "calls": calls}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    root, objdump = map(Path, sys.argv[1:])
    source = Path(__file__).resolve().parents[2] / "lean/Models/QuicAppPendingLinked.lean"
    model = source.read_text()
    images = {}
    for isa in CALL:
        match = re.search(rf"def {isa} : List UInt8 :=\s*\[([^\]]+)\]", model)
        require(match is not None, f"missing model image for {isa}")
        images[isa] = bytes(int(byte, 16) for byte in re.findall(r"0x[0-9a-f]{2}", match[1]))
    report = {"llvm-objdump": digest(objdump.read_bytes()), "targets": {}}
    for profile in sorted(FORMATS):
        artifact = root / profile / "app-pending-image"
        if not artifact.is_file():
            artifact = root / profile / ("runner.exe" if profile.startswith("windows-") else "runner")
        report["targets"][profile] = check(str(objdump), artifact, profile, images[profile.split("-")[1]])
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

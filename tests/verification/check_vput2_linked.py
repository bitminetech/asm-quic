"""Bind the sealed Vput2 image and every direct incoming edge in one runner."""

from collections import Counter
import hashlib
import re
import subprocess
import tempfile
from pathlib import Path

from check_linked_leaf import direct_target, macho, module, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges


SYMBOL = "quic_vput2"
CALLERS = {"quic_packet_finish": 1, "quic_frames_out": 1, "quic_stream_frame": 1}
INSTRUCTION = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f ]+)\t(.+)$")
LABEL = re.compile(r"^([a-f0-9]+) <([^>]+)>:$")
BRANCHES = {
    "x86_64": re.compile(r"^(?:callq?|j[a-z]+|loop[a-z]*)$"),
    "arm64": re.compile(r"^(?:b(?:\.[a-z]+)?|bl|cbn?z|tbn?z)$"),
    "riscv64": re.compile(r"^(?:jal|j|b(?:eq|ne|lt|ge|gt|le)(?:u|z)?|c\.(?:j|beqz|bnez))$"),
}
TARGET_ADDRESS = re.compile(r"(?:^|,\s*)0x([a-f0-9]+)(?:\s|$)")


def disassemble(objdump, artifact, isa, image):
    text = subprocess.check_output([objdump, "-d", artifact], text=True)
    labels = [m for line in text.splitlines() if (m := LABEL.fullmatch(line)) and m[2] == SYMBOL]
    require(len(labels) == 1, "expected one Vput2 entry")
    entry = int(labels[0][1], 16)
    alignment = 1 if isa == "x86_64" else 4
    require(entry % alignment == 0, "misaligned Vput2 entry")
    # RV64 includes two bytes from the following NOP in its final aligned fetch.
    size = len(image) - (2 if isa == "riscv64" else 0)
    edges, reached, instructions = [], bytearray(), {}
    caller = ""
    for line in text.splitlines():
        label = LABEL.fullmatch(line)
        if label:
            caller = label[2]
            continue
        record = INSTRUCTION.fullmatch(line)
        if not record:
            continue
        site, raw, assembly = int(record[1], 16), record[2].strip(), record[3].strip()
        if edges and site == edges[-1][1] + len(edges[-1][2]):
            instructions[site] = (bytes.fromhex(raw) if isa == "x86_64" or " " in raw else
                                  int(raw, 16).to_bytes(len(raw) // 2, "little"))
        mnemonic, _, operands = assembly.partition("\t")
        target = TARGET_ADDRESS.search(operands) if BRANCHES[isa].fullmatch(mnemonic) else None
        if target and entry <= int(target[1], 16) < entry + len(image):
            require(mnemonic == {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}[isa],
                    f"unexpected direct edge into Vput2 at {site:#x}")
            require(int(target[1], 16) == direct_target(isa, site, raw) == entry,
                    f"call does not target the first Vput2 byte at {site:#x}")
            encoded = bytes.fromhex(raw) if isa == "x86_64" else int(raw, 16).to_bytes(4, "little")
            edges.append((caller, site, encoded))
        if entry <= site < entry + size:
            require(site == entry + len(reached), "gap in decoded Vput2 image")
            encoding = bytes.fromhex(raw) if isa == "x86_64" else int(raw, 16).to_bytes(len(raw) // 2, "little")
            reached.extend(encoding)
    require(reached == image[:size], "decoded instruction bytes differ from Lean image")
    require(Counter(caller for caller, _, _ in edges) == CALLERS, "unexpected Vput2 caller roster")
    return entry, size, edges, instructions


def check(objdump, artifact, target, image, digest):
    os_name, isa = target.split("-")
    entry, size, edges, instructions = disassemble(objdump, artifact, isa, image)
    root = Path(__file__).resolve().parents[1] / "runner"
    data = artifact.read_bytes()
    if os_name == "macos":
        info = macho(artifact, image, SYMBOL, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "Mach-O symbol disagrees with the decoder")
        regions, relocations = macho_ranges(data, objdump, artifact)
        label, page = "Mach-O", (16384 if isa == "arm64" else 4096)
    else:
        with tempfile.TemporaryDirectory(prefix="vput2-linked-image-") as scratch:
            symbol = Path(scratch) / "symbol.bin"
            symbol.write_bytes(image[:size])
            symbol_digest = hashlib.sha256(image[:size]).hexdigest()
            if os_name == "linux":
                elf = module(root / "check_put16_arm64_image.py", "leaf_elf")
                elf.check(artifact, symbol, symbol_digest, SYMBOL, size, 0, size,
                          {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa])
                regions, relocations = elf_ranges(data, isa)
                label, page = "ELF", 4096
            else:
                pe = module(root / "check_put16_arm64_pe.py", "leaf_pe")
                pe.check_image(artifact, symbol, symbol_digest, SYMBOL, {"x86_64": 0x8664, "arm64": 0xaa64}[isa])
                regions, relocations = pe_ranges(data)
                label, page = "PE", 4096
    protected = [(entry, image)]
    calls = []
    for caller, pc, raw in edges:
        resume = pc + len(raw)
        require(resume in instructions, f"missing Vput2 continuation at {resume:#x}")
        after = instructions[resume]
        require(resume + len(after) <= entry or pc >= entry + len(image),
                f"call or continuation overlaps Vput2 at {pc:#x}")
        protected.extend([(pc, raw), (resume, after)])
        calls.append({"caller": caller, "site": hex(pc), "bytes": raw.hex(),
                      "continuation": hex(resume), "continuation_bytes": after.hex()})
    check_ranges(data, regions, relocations, protected, page)
    return {"entry": hex(entry), "format": label, "image_sha256": digest, "calls": calls}

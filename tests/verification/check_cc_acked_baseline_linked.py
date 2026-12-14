"""Bind the congestion ACK leaf entry and all direct incoming edges to a sealed runner."""

from collections import Counter
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

from check_linked_leaf import macho, module, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS

RUNNER = Path(__file__).resolve().parents[1] / "runner"
sys.path.insert(0, str(RUNNER))
from check_rd24_linked import direct_target, encoded_bytes  # noqa: E402

SYMBOL = "quic_cc_acked"
SIZES = {"x86_64": 97, "arm64": 132, "riscv64": 120}
# The four-argument implementation prefixes the complete earlier leaf
# with a load and an early return for an underused window.
RFC_SIZES = {"x86_64": 108, "arm64": 148, "riscv64": 136}
CALLERS = {"quic_on_ack": 1}
CALL_LENGTH = {"x86_64": 5, "arm64": 4, "riscv64": 4}
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}


def disassemble(objdump, artifact, isa, image, sizes):
    code = subprocess.check_output([objdump, "-d", artifact], text=True)
    lines = code.splitlines()
    entries = [int(m[1], 16) for line in lines if (m := LABEL.fullmatch(line)) and m[2] == SYMBOL]
    require(len(entries) == 1, "expected exactly one congestion ACK leaf entry")
    entry = entries[0]
    require(isa == "x86_64" or entry % 4 == 0, "misaligned congestion ACK leaf entry")
    size = sizes[isa]
    require(len(image) == size, "unexpected fetch image size")
    caller = ""
    edges, reached, retired, instructions = [], bytearray(), [], {}
    branches = []
    for line in lines:
        if label := LABEL.fullmatch(line):
            caller = label[2]
            continue
        if not (m := INSTRUCTION.fullmatch(line)):
            continue
        site, asm = int(m[1], 16), m[3].strip()
        encoding = m[2].strip()
        raw = bytes.fromhex(encoding) if " " in encoding else encoded_bytes(encoding, isa)
        instructions[site] = raw
        mnemonic, _, operand = asm.partition("\t")
        target = TARGET_ADDRESS.search(operand) if BRANCHES[isa].fullmatch(mnemonic) else None
        in_leaf = entry <= site < entry + size
        if target and not in_leaf and entry <= int(target[1], 16) < entry + size:
            require(mnemonic == CALL[isa] and
                    int(target[1], 16) == direct_target(isa, site, raw) == entry,
                    f"unexpected direct edge into congestion ACK leaf at {site:#x}")
            edges.append((caller, site, raw))
        if in_leaf:
            if BRANCHES[isa].fullmatch(mnemonic):
                require(mnemonic != CALL[isa] and target and entry <= int(target[1], 16) < entry + size,
                        f"congestion ACK leaf transfers control outside its leaf at {site:#x}")
                branches.append((site - entry, int(target[1], 16) - entry))
            require(site == entry + len(reached), "gap in decoded congestion ACK leaf image")
            retired.append((site - entry, len(raw)))
            reached.extend(raw)
    require(reached == image, "decoded instruction bytes differ from Lean image")
    require(Counter(caller for caller, _, _ in edges) == CALLERS, "unexpected congestion ACK leaf caller roster")
    retire_sites = {site for site, _ in retired}
    require(all(target in retire_sites for _, target in branches), "branch enters the middle of an instruction")
    return entry, edges, instructions, retired, branches


def check(objdump, artifact, target, image, digest, padding, *, sizes=SIZES):
    os_name, isa = target.split("-")
    entry, edges, instructions, retired, branches = disassemble(objdump, artifact, isa, image, sizes)
    size = sizes[isa]
    data = artifact.read_bytes()
    if os_name == "macos":
        info = macho(artifact, image, SYMBOL, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "Mach-O symbol disagrees with the decoder")
        regions, relocations = macho_ranges(data, objdump, artifact)
        label, page = "Mach-O", (16384 if isa == "arm64" else 4096)
    else:
        with tempfile.TemporaryDirectory(prefix="cc-acked-image-") as scratch:
            symbol = Path(scratch) / "symbol.bin"
            symbol.write_bytes(image[:size])
            symbol_digest = hashlib.sha256(image[:size]).hexdigest()
            if os_name == "linux":
                elf = module(RUNNER / "check_put16_arm64_image.py", "leaf_elf")
                elf.check(artifact, symbol, symbol_digest, SYMBOL, size, 0, size,
                          {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa])
                regions, relocations = elf_ranges(data, isa)
                label, page = "ELF", 4096
            else:
                pe = module(RUNNER / "check_put16_arm64_pe.py", "leaf_pe")
                pe.check_image(artifact, symbol, symbol_digest, SYMBOL, {"x86_64": 0x8664, "arm64": 0xaa64}[isa])
                regions, relocations = pe_ranges(data)
                label, page = "PE", 4096
    padding = bytes(padding)
    if isa == "riscv64":
        decoded_fetches = []
        for offset, width in retired:
            if offset % 4 == 0:
                decoded_fetches.append((offset, 4))
            else:
                decoded_fetches.append((offset, 2))
                if width == 4:
                    decoded_fetches.append((offset + 2, 2))
        require(retired[-1] == (size - 4, 4), "unexpected terminal return encoding width")
    else:
        decoded_fetches = retired
    require(not padding, "unexpected terminal fetch padding")
    require(max(off + width for off, width in decoded_fetches) == len(image) + len(padding),
            "fetch extent differs from registered image and padding")
    protected = [(entry, image + padding)]
    calls = []
    for caller, pc, raw in edges:
        continuation = pc + len(raw)
        require(continuation in instructions, f"no decoded continuation at {continuation:#x}")
        resumed = instructions[continuation]
        require(len(raw) == CALL_LENGTH[isa],
                f"unexpected direct call width at {pc:#x}")
        require(continuation + len(resumed) <= entry or pc >= entry + len(image) + len(padding),
                f"call or continuation overlaps the congestion ACK leaf image at {pc:#x}")
        protected.extend([(pc, raw), (continuation, resumed)])
        calls.append({"caller": caller, "site": hex(pc), "bytes": raw.hex(),
                      "displacement": entry - pc,
                      "encoded_displacement": entry - (continuation if isa == "x86_64" else pc),
                      "continuation": hex(continuation),
                      "continuation_bytes": resumed.hex()})
    check_ranges(data, regions, relocations, protected, page)
    return {"entry": hex(entry), "format": label, "page_size": page,
            "image_sha256": digest, "calls": calls, "retire_sites": [offset for offset, _ in retired],
            "branches": [list(branch) for branch in branches],
            "fetch_sites": [list(site) for site in decoded_fetches], "terminal_padding": padding.hex()}

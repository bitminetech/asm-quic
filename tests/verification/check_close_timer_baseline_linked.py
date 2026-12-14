"""Bind the timer, its callers, and its nested PTO execution in a sealed runner."""

from collections import Counter
import hashlib

from pathlib import Path
import subprocess
import sys
import tempfile

from check_append_in_linked import jump_target
from check_linked_leaf import macho, module, require
from check_pto_period_baseline_linked import check as check_pto
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS

RUNNER = Path(__file__).resolve().parents[1] / "runner"
sys.path.insert(0, str(RUNNER))
from check_rd24_linked import direct_target, encoded_bytes  # noqa: E402

SYMBOL = "quic_close_timer"
CALLERS = {
    SYMBOL: {"quic_conn_close": 1, "quic_conn_drain": 1},
    "quic_phase_start": {"quic_packet_in": 1, "quic_maybe_key_update": 1},
}
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}


def tail_target(isa, pc, raw):
    if isa == "x86_64" and len(raw) == 2 and raw[0] == 0xeb:
        return pc + 2 + int.from_bytes(raw[1:], "little", signed=True)
    return jump_target(isa, pc, raw)


def disassemble(objdump, artifact, isa, image, entry, callee, tails=False, symbol=SYMBOL):
    lines = subprocess.check_output([objdump, "-d", artifact], text=True).splitlines()
    entries = [int(m[1], 16) for line in lines if (m := LABEL.fullmatch(line)) and m[2] == symbol]
    require(entries == [entry], "timer symbol differs from registered entry")
    caller = ""
    instructions, edges, nested, offsets = {}, [], [], []
    reached = bytearray()
    for line in lines:
        if label := LABEL.fullmatch(line):
            caller = label[2]
            continue
        if not (decoded := INSTRUCTION.fullmatch(line)):
            continue
        site, raw, asm = int(decoded[1], 16), decoded[2].strip(), decoded[3].strip()
        raw = bytes.fromhex(raw) if " " in raw else encoded_bytes(raw, isa)
        instructions[site] = raw
        mnemonic, _, operands = asm.partition("\t")
        target = TARGET_ADDRESS.search(operands) if BRANCHES[isa].fullmatch(mnemonic) else None
        target = int(target[1], 16) if target else None
        inside = entry <= site < entry + len(image)
        if target is not None and not inside and entry <= target < entry + len(image):
            expected = {"x86_64": "jmp", "arm64": "b", "riscv64": "j"}[isa] if tails else CALL[isa]
            decode = tail_target if tails else direct_target
            require(mnemonic == expected and target == decode(isa, site, raw) == entry,
                    f"unexpected incoming edge at {site:#x}")
            edges.append((caller, site, raw))
        if inside:
            require(site == entry + len(reached), "gap in decoded timer image")
            offsets.append(site - entry)
            reached.extend(raw)
            if mnemonic == CALL[isa]:
                require(target == direct_target(isa, site, raw) == callee, "unexpected nested call")
                nested.append((site, raw))
            elif BRANCHES[isa].fullmatch(mnemonic):
                require(target is not None and entry <= target < entry + len(image),
                        f"timer branch leaves the registered image at {site:#x}")
    require(reached == image, "linked timer bytes differ from the Lean image")
    require(Counter(caller for caller, _, _ in edges) == CALLERS[symbol], "unexpected timer caller roster")
    require(len(nested) == 1, "expected exactly one nested PTO call")
    return instructions, sorted(edges, key=lambda edge: edge[1]), nested[0], offsets


def ranges(objdump, artifact, target, image, entry, *, symbol=SYMBOL):
    os_name, isa = target.split("-")
    data = artifact.read_bytes()
    if os_name == "macos":
        info = macho(artifact, image, symbol, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "Mach-O entry differs from disassembler")
        regions, relocations = macho_ranges(data, objdump, artifact)
        return data, regions, relocations, "Mach-O", 16384 if isa == "arm64" else 4096
    with tempfile.TemporaryDirectory(prefix="close-timer-blob-") as scratch:
        blob = Path(scratch) / "timer.bin"
        blob.write_bytes(image)
        digest = hashlib.sha256(image).hexdigest()
        if os_name == "linux":
            elf = module(RUNNER / "check_put16_arm64_image.py", "timer_elf")
            elf.check(artifact, blob, digest, symbol, len(image), 0, len(image),
                      {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa])
            regions, relocations = elf_ranges(data, isa)
            return data, regions, relocations, "ELF", 4096
        pe = module(RUNNER / "check_put16_arm64_pe.py", "timer_pe")
        pe.check_image(artifact, blob, digest, symbol, {"x86_64": 0x8664, "arm64": 0xaa64}[isa])
        regions, relocations = pe_ranges(data)
        return data, regions, relocations, "PE", 4096


def check(objdump, artifact, target, image, pto_image, pto_digest, registration, *, tails=False, symbol=SYMBOL):
    entry, sites, callpc, continuation, pto, retired, tail = registration
    isa = target.split("-")[1]
    instructions, edges, (actual_call, raw), offsets = disassemble(objdump, artifact, isa, image, entry, pto, tails, symbol)
    require(offsets == retired, "decoded retirement offsets differ from Lean")
    require(actual_call == callpc and callpc + len(raw) == continuation, "nested continuation differs from Lean")
    require(continuation in instructions, "missing nested continuation instruction")
    incoming = [(entry - pc, list(code), list(instructions[pc + len(code)])) for _, pc, code in edges]
    if tails:
        incoming = [(entry - pc, list(code)) for _, pc, code in edges]
    require(incoming == sites, "incoming call or continuation bytes differ from Lean")
    data, regions, relocations, boundary, page = ranges(objdump, artifact, target, image, entry, symbol=symbol)
    protected = [(entry, image + bytes(tail))]
    calls = []
    for caller, pc, code in edges:
        if tails:
            protected.append((pc, code))
            calls.append({"caller": caller, "site": hex(pc), "bytes": code.hex(),
                          "target": hex(entry), "return": "inherited"})
            continue
        next_pc = pc + len(code)
        next_code = instructions[next_pc]
        protected.extend([(pc, code), (next_pc, next_code)])
        calls.append({"caller": caller, "site": hex(pc), "bytes": code.hex(),
                      "continuation": hex(next_pc), "continuation_bytes": next_code.hex()})
    check_ranges(data, regions, relocations, protected, page)
    pto_binding = check_pto(objdump, artifact, target, pto_image, pto_digest, iso_padding(isa))
    require(int(pto_binding["entry"], 16) == pto, "PTO linked symbol differs from Lean")
    nested = [site for site in pto_binding["calls"] if site["caller"] == symbol]
    require(len(nested) == 1 and int(nested[0]["site"], 16) == callpc and
            int(nested[0]["continuation"], 16) == continuation, "PTO checker disagrees on nested binding")
    return {"entry": hex(entry), "format": boundary, "page_size": page, "calls": calls,
            "retire_sites": offsets, "fetch_tail": bytes(tail).hex(), "nested": nested[0],
            "pto_entry": hex(pto), "pto_image_sha256": pto_digest}


def iso_padding(isa):
    """Return the additional bytes covered by the checked PTO fetch model."""
    return [0x13, 0] if isa == "riscv64" else []

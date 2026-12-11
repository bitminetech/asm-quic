"""Check the sealed QUIC wake deadline bytes and call sites in seven runners."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess


PROFILES = {
    "linux-x86_64", "linux-arm64", "linux-riscv64",
    "windows-x86_64", "windows-arm64", "macos-x86_64", "macos-arm64",
}
CALLERS = {"quic_step": 1, "quic_conn_deadline": 8}
SYMBOL = re.compile(r"^([0-9a-fA-F]+) <([^>]+)>:$")
INSN = re.compile(r"^\s*([0-9a-fA-F]+): ([0-9a-fA-F ]+)\t(.*)$")
CALL = re.compile(r"^(?:callq?|bl|jal)\s+0x([0-9a-fA-F]+)(?:\s|$)")


def sign_extend(n, bits):
    return n - (1 << bits) if n & (1 << (bits - 1)) else n


def direct_target(isa, pc, code):
    if isa == "x86_64":
        if len(code) == 5 and code[0] == 0xE8:
            return pc + 5 + int.from_bytes(code[1:], "little", signed=True)
        return None
    if len(code) != 4:
        return None
    word = int.from_bytes(code, "little")
    if isa == "arm64":
        if word >> 26 == 0b100101:
            return pc + (sign_extend(word & 0x3FFFFFF, 26) << 2)
        return None
    if word & 0xFFF == 0x0EF:
        imm = ((word >> 31) << 20) | (((word >> 12) & 0xFF) << 12)
        imm |= (((word >> 20) & 1) << 11) | (((word >> 21) & 0x3FF) << 1)
        return pc + sign_extend(imm, 21)
    return None


def inspect(isa, image, assembly):
    symbols = {}
    instructions = []
    label = None
    for line in assembly.splitlines():
        if symbol := SYMBOL.match(line):
            addr, label = symbol.groups()
            symbols[label] = int(addr, 16)
        elif insn := INSN.match(line):
            addr, raw, mnemonic = insn.groups()
            words = raw.split()
            if isa == "x86_64":
                code = bytes.fromhex(raw)
            else:
                code = b"".join(int(w, 16).to_bytes(len(w) // 2, "little") for w in words)
            instructions.append((int(addr, 16), label, code, mnemonic))

    entry = symbols["quic_wake_at"]
    data = {}
    sites = {}
    for i, (pc, caller, code, mnemonic) in enumerate(instructions):
        if entry <= pc < entry + len(image) + (2 if isa == "riscv64" else 0):
            data.update((pc + i, b) for i, b in enumerate(code))
        if call := CALL.match(mnemonic):
            decoded = direct_target(isa, pc, code)
            if decoded == entry or int(call[1], 16) == entry:
                if decoded != entry or int(call[1], 16) != entry or pc in sites:
                    raise ValueError(f"inconsistent direct call at {pc:#x}")
                next_pc, _, continuation, _ = instructions[i + 1]
                if next_pc != pc + len(code):
                    raise ValueError(f"missing linked continuation at {pc:#x}")
                sites[pc] = (caller.removeprefix("_"), code, continuation)
    if bytes(data.get(a, -1) for a in range(entry, entry + len(image))) != image:
        raise ValueError(f"linked instruction bytes differ at {entry:#x}")
    if isa == "riscv64" and bytes(data.get(entry + 14 + i, -1) for i in range(2)) != b"\x01\x00":
        raise ValueError("missing RISC-V RET fetch pad")
    if Counter(caller for caller, _, _ in sites.values()) != CALLERS:
        raise ValueError(f"unexpected callers at {entry:#x}: {sites}")
    if isa == "riscv64" and entry % 4:
        raise ValueError("RISC-V fetch granules require a 4-byte-aligned entry")
    return entry, sites


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("images", type=Path)
    parser.add_argument("objdump", type=Path)
    parser.add_argument("--lean", type=Path, help="emit kernel-checkable linked image and continuation obligations")
    args = parser.parse_args()
    artifacts = json.loads(args.manifest.read_text())["artifacts"]
    if set(artifacts) != PROFILES:
        raise ValueError("runner profiles differ from the seven supported targets")
    checked = ["import Expected.QuicWakeAtImages", "", "open Quic.WakeAt.Registered", ""]
    names = {
        "linux-arm64": "linuxArm", "windows-arm64": "windowsArm", "macos-arm64": "macosArm",
        "linux-x86_64": "linuxX86", "windows-x86_64": "windowsX86", "macos-x86_64": "macosX86",
        "linux-riscv64": "linuxRV",
    }
    for profile, record in sorted(artifacts.items()):
        runner = args.root / record["path"]
        contents = runner.read_bytes()
        if len(contents) != record["size"] or hashlib.sha256(contents).hexdigest() != record["sha256"]:
            raise ValueError(f"runner has changed: {runner}")
        isa = profile.split("-", 1)[1]
        expected = (args.images / f"{isa}.bin").read_bytes()
        assembly = subprocess.check_output([args.objdump, "-d", runner], text=True)
        entry, calls = inspect(isa, expected, assembly)
        tag = "." + names[profile]
        def bytes_literal(data):
            return "[" + ", ".join(f"0x{byte:02x}" for byte in data) + "]"
        checked.append(f"example : linkedEntry {tag} = {entry:#x} := by decide +kernel")
        checked.append(f"example : image {tag} = {bytes_literal(expected)} := by decide +kernel")
        if isa == "riscv64":
            checked.append(f"example : rvFetchImage = {bytes_literal(expected + bytes((1, 0)))} := by decide +kernel")
        rows = [f"({pc-entry:#x}, {bytes_literal(code)}, {bytes_literal(cont)})"
                for pc, (_, code, cont) in sorted(calls.items())]
        checked.append(
            f"example : (incoming {tag}).map (fun s => (s.offset, s.call, s.continuation)) = [\n  "
            + ",\n  ".join(rows) + "\n] := by decide +kernel\n")
        print(f"{profile} {entry:#x} {len(expected)} bytes; " +
              ", ".join(f"{caller}@{pc:#x}+{pc-entry:#x}={code.hex()}/{cont.hex()}"
                        for pc, (caller, code, cont) in sorted(calls.items())))

    if args.lean:
        args.lean.write_text("\n".join(checked))


if __name__ == "__main__":
    main()

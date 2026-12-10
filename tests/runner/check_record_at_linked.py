"""Check the sealed QUIC record lookup bytes and call sites in seven runners."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


PROFILES = {
    "linux-x86_64", "linux-arm64", "linux-riscv64",
    "windows-x86_64", "windows-arm64", "macos-x86_64", "macos-arm64",
}
CALLERS = {
    "quic_record_sent", "quic_ring_tidy", "quic_drop_space_records",
    "quic_on_ack", "quic_detect_loss", "quic_crypto_unacked",
}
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

    entry = symbols["quic_record_at"]
    data = {}
    sites = {}
    for pc, caller, code, mnemonic in instructions:
        if entry <= pc < entry + len(image):
            data.update((pc + i, b) for i, b in enumerate(code))
        if call := CALL.match(mnemonic):
            decoded = direct_target(isa, pc, code)
            if decoded == entry or int(call[1], 16) == entry:
                if decoded != entry or int(call[1], 16) != entry or caller in sites:
                    raise ValueError(f"inconsistent direct call at {pc:#x}")
                sites[caller] = pc
    if bytes(data[a] for a in sorted(data)) != image:
        raise ValueError(f"linked instruction bytes differ at {entry:#x}")
    if set(sites) != CALLERS:
        raise ValueError(f"unexpected callers at {entry:#x}: {sites}")
    return entry, sites


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("images", type=Path)
    parser.add_argument("objdump", type=Path)
    args = parser.parse_args()
    artifacts = json.loads(args.manifest.read_text())["artifacts"]
    if set(artifacts) != PROFILES:
        raise ValueError("runner profiles differ from the seven supported targets")
    for profile, record in sorted(artifacts.items()):
        runner = args.root / record["path"]
        contents = runner.read_bytes()
        if len(contents) != record["size"] or hashlib.sha256(contents).hexdigest() != record["sha256"]:
            raise ValueError(f"runner has changed: {runner}")
        isa = profile.split("-", 1)[1]
        expected = (args.images / f"{isa}.bin").read_bytes()
        assembly = subprocess.check_output([args.objdump, "-d", runner], text=True)
        entry, calls = inspect(isa, expected, assembly)
        print(f"{profile} {entry:#x} {len(expected)} bytes; " +
              ", ".join(f"{site}@{address:#x}" for site, address in sorted(calls.items())))


if __name__ == "__main__":
    main()

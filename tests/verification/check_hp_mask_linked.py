#!/usr/bin/env python3
"""Check the seven independently built header-protection runners."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_linked_leaf import direct_target, macho, module, require


MANIFEST = "2bb0a44ca6c57b88126126ae5bff82b8709dbb4a2fabb5fef99c8850f3219b0a"
BUILD = "c60628d764aa798e63a7bf1d0c1243107d2638a5"
CRYPTO = "6df4597fa0c3584d5eef4f89cbc647797316853d"
IMAGES = {
    "x86_64": (153, 107, "a10ec33cf8fb99ccee9a826e703b1b74c639ab61fb2ba0eb9819be4ec6033b03"),
    "arm64": (156, 108, "9722af97f276c8b6f754c9f0d1fbd906851668dd2c65d537c7ebbf2b42acd46d"),
    "riscv64": (120, 72, "b85c20406a41699e33ce9402b2d6ff8b35e1c857b0aa27a57fa0c54624124f32"),
}
ENTRIES = {
    "linux-x86_64": (0x238430, 0x245a80, "e8 e0 d5 00 00"),
    "linux-arm64": (0x248620, 0x255a70, "940034f9"),
    "linux-riscv64": (0x4e5d0, 0x59b30, "5180b0ef"),
    "windows-x86_64": (0x140013db0, 0x140009b10, "e8 f0 5c ff ff"),
    "windows-arm64": (0x1400121f0, 0x140009e80, "97ffdf09"),
    "macos-x86_64": (0x100009ac0, 0x100017110, "e8 e0 d5 00 00"),
    "macos-arm64": (0x100009300, 0x100016750, "940034f9"),
}
GRAPH = {
    "ctr": {"expand", "ctr_xor"},
    "expand": {"bitslice", "sbox"},
    "ctr_xor": {"encrypt4"},
    "encrypt4": {"bitslice", "sbox", "mix"},
    "bitslice": set(),
    "sbox": set(),
    "mix": set(),
}
SYMBOL = re.compile(r"^([0-9a-f]+) <([^>]+)>:$")
INSTRUCTION = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f ]+)\t(.+)$")
DIRECT = re.compile(r"(?:callq|bl|jal)\s+0x([0-9a-f]+)\s+<([^>]+)>$")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def raw_bytes(arch, raw):
    if arch == "x86_64":
        return bytes.fromhex(raw)
    return int(raw, 16).to_bytes(len(raw.strip()) // 2, "little")


def disassemble(objdump, path):
    symbols = {}
    current = None
    for line in subprocess.check_output([objdump, "-d", str(path)], text=True).splitlines():
        symbol = SYMBOL.fullmatch(line)
        if symbol:
            addr, current = symbol.groups()
            symbols[current] = (int(addr, 16), [])
        elif current is not None and (insn := INSTRUCTION.fullmatch(line)):
            addr, raw, assembly = insn.groups()
            symbols[current][1].append((int(addr, 16), raw.strip(), assembly.strip()))
    return symbols


def verify_mapping(osname, arch, artifact, image, symbol, objdump):
    folder = Path(__file__).resolve().parents[1] / "runner"
    if osname == "macos":
        macho(artifact, image, symbol, {"x86_64": 0x01000007, "arm64": 0x0100000c}[arch], objdump)
        return
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "image"
        path.write_bytes(image)
        if osname == "linux":
            elf = module(folder / "check_put16_arm64_image.py", "hp_elf")
            machine = {"x86_64": 62, "arm64": 183, "riscv64": 243}[arch]
            elf.check(artifact, path, sha(image), symbol, len(image), 0, len(image), machine)
        else:
            pe = module(folder / "check_put16_arm64_pe.py", "hp_pe")
            pe.check_image(artifact, path, sha(image), symbol, {"x86_64": 0x8664, "arm64": 0xaa64}[arch])


def check_edges(arch, symbols, helper, prefix, entry, callee, call_offset):
    def calls(code):
        for addr, raw, asm in code:
            if match := DIRECT.fullmatch(asm):
                target, name = match.groups()
                yield addr, raw, int(target, 16), name
            else:
                require(asm.split()[0] not in ("callq", "bl", "jal", "blr", "jalr"),
                        f"unchecked call at {addr:#x}: {asm}")

    ctr = prefix + "ctr"
    require(symbols[ctr][0] == callee, "CTR symbol address differs")
    require([(addr, dest, name) for addr, _, dest, name in calls(symbols[helper][1])]
            == [(entry + call_offset, callee, ctr)], "unexpected helper call graph")
    callers = {}
    for name, (_, code) in symbols.items():
        for addr, raw, asm in code:
            match = DIRECT.fullmatch(asm)
            if not match or (match[2] != helper and int(match[1], 16) != entry):
                continue
            require(match[2] == helper and direct_target(arch, addr, raw) == entry, "invalid inbound call")
            require(name not in callers, f"duplicate inbound call from {name}")
            callers[name] = hex(addr)
    require(set(callers) == {"quic_seal", "quic_unprotect"}, "unexpected inbound call graph")

    crypto = {}
    for name, expected in GRAPH.items():
        addr, code = symbols[ctr if name == "ctr" else "crypto_aes128_" + name]
        calls_seen = set()
        for site, raw, target, destination in calls(code):
            require(destination.startswith("crypto_aes128_"), f"nonlocal AES call to {destination}")
            require(direct_target(arch, site, raw) == target == symbols[destination][0], "AES call target mismatch")
            calls_seen.add(destination.removeprefix("crypto_aes128_"))
        require(calls_seen == expected, f"unexpected AES call graph for {name}")
        crypto[name] = {
            "entry": hex(addr),
            "symbol_bytes_sha256": sha(b"".join(raw_bytes(arch, raw) for _, raw, _ in code)),
        }
    return callers, crypto


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("manifest", "artifact-root", "images", "objdump"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    raw = args.manifest.read_bytes()
    require(sha(raw) == MANIFEST, "independent runner manifest changed")
    manifest = json.loads(raw)
    require(manifest["source_commit"] == BUILD and manifest["dependency_commit"] == CRYPTO, "wrong source identity")
    require(set(manifest["artifacts"]) == set(ENTRIES), "wrong profile set")
    require(sha(args.objdump.read_bytes()) == manifest["tools"]["llvm-objdump"], "wrong disassembler")

    for profile, (entry, callee, raw_call) in ENTRIES.items():
        osname, arch = profile.split("-")
        size, call_offset, digest = IMAGES[arch]
        original = (args.images / f"{arch}.bin").read_bytes()
        require(len(original) == size and sha(original) == digest, "independent wrapper bytes changed")
        replacement = raw_bytes(arch, raw_call)
        image = original[:call_offset] + replacement + original[call_offset + len(replacement):]
        require(direct_target(arch, entry + call_offset, raw_call) == callee, "relative call does not bind directly")
        info = manifest["artifacts"][profile]
        artifact = args.artifact_root / info["path"]
        data = artifact.read_bytes()
        require(len(data) == info["size"] and sha(data) == info["sha256"], "wrong linked artifact")
        helper = "quic_hp_mask"
        verify_mapping(osname, arch, artifact, image, helper, args.objdump)
        symbols = disassemble(args.objdump, artifact)
        require(symbols[helper][0] == entry, "wrong wrapper entry")
        prefix = "_crypto_aes128_" if osname == "macos" else "crypto_aes128_"
        callers, crypto = check_edges(arch, symbols, helper, prefix, entry, callee, call_offset)
        print(json.dumps({"target": profile, "wrapper": hex(entry), "wrapper_sha256": sha(image),
                          "inbound_sites": callers, "crypto": crypto}, sort_keys=True))


if __name__ == "__main__":
    main()

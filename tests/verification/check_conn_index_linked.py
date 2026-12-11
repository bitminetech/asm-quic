"""Compare independently frozen Lean registrations against sealed development runners."""

import argparse
import ast
import hashlib
import json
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

SYMBOL = "quic_conn_index"
SIZES = {"x86_64": 23, "arm64": 40, "riscv64": 22}
CALLERS = ["quic_conn_new", "quic_stream_new"]
CALL_LENGTH = {"x86_64": 5, "arm64": 4, "riscv64": 4}
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}


def disassemble(objdump, artifact, isa, image, retire_sites):
    code = subprocess.check_output([objdump, "-d", artifact], text=True)
    lines = code.splitlines()
    entries = [int(m[1], 16) for line in lines if (m := LABEL.fullmatch(line)) and m[2] == SYMBOL]
    require(len(entries) == 1, "expected exactly one connection-slot index entry")
    entry = entries[0]
    require(isa == "x86_64" or entry % 4 == 0, "misaligned connection-slot index entry")
    size = SIZES[isa]
    require(len(image) == size, "unexpected fetch image size")
    caller = ""
    edges, reached, retired, instructions = [], bytearray(), [], {}
    for line in lines:
        if label := LABEL.fullmatch(line):
            caller = label[2]
        if not (m := INSTRUCTION.fullmatch(line)):
            continue
        site, asm = int(m[1], 16), m[3].strip()
        encoding = m[2].strip()
        raw = bytes.fromhex(encoding) if " " in encoding else encoded_bytes(encoding, isa)
        instructions[site] = raw
        mnemonic, _, operand = asm.partition("\t")
        target = TARGET_ADDRESS.search(operand) if BRANCHES[isa].fullmatch(mnemonic) else None
        if target and entry <= int(target[1], 16) < entry + len(image):
            require(not entry <= site < entry + size and mnemonic == CALL[isa] and
                    int(target[1], 16) == direct_target(isa, site, raw) == entry,
                    f"unexpected direct edge into connection-slot index at {site:#x}")
            edges.append((caller, site, raw))
        if entry <= site < entry + size:
            require(site == entry + len(reached), "gap in decoded connection-slot index image")
            retired.append(site - entry)
            reached.extend(raw)
    require(reached == image, "decoded instruction bytes differ from Lean image")
    require(retired == retire_sites, "decoded instruction positions differ from Lean")
    require([caller for caller, _, _ in edges] == CALLERS, "unexpected connection-slot index caller roster")
    return entry, edges, instructions


def check(objdump, artifact, target, image, digest, linked_entry, incoming, retire_sites, fetch_sites, padding, setup):
    os_name, isa = target.split("-")
    entry, edges, instructions = disassemble(objdump, artifact, isa, image, retire_sites)
    require(entry == linked_entry, "linked entry differs from the Lean registration")
    size = SIZES[isa]
    data = artifact.read_bytes()
    if os_name == "macos":
        info = macho(artifact, image, SYMBOL, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "Mach-O symbol disagrees with the decoder")
        regions, relocations = macho_ranges(data, objdump, artifact)
        label, page = "Mach-O", (16384 if isa == "arm64" else 4096)
    else:
        with tempfile.TemporaryDirectory(prefix="connection-slot-image-") as scratch:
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
    require(max(off + width for off, width in fetch_sites) == len(image) + len(padding),
            "fetch extent differs from registered image and padding")
    protected = [(entry, image + padding)]
    calls = []
    for (caller, pc, raw), (offset, call, resume) in zip(edges, incoming, strict=True):
        continuation = pc + len(raw)
        require(continuation in instructions, f"no decoded continuation at {continuation:#x}")
        first = instructions[continuation]
        second = continuation + len(first)
        require(second in instructions, f"no decoded index store at {second:#x}")
        resumed = first + instructions[second]
        require(pc == entry + offset and len(raw) == CALL_LENGTH[isa] and raw == bytes(call) and resumed == bytes(resume),
                f"unexpected call or continuation bytes at {pc:#x}")
        setup_start = pc - len(setup)
        assembled = bytearray()
        while len(assembled) < len(setup):
            address = setup_start + len(assembled)
            require(address in instructions, f"no decoded call preparation at {address:#x}")
            assembled.extend(instructions[address])
        require(assembled == setup, f"unexpected call preparation at {setup_start:#x}")
        require(continuation + len(resumed) <= entry or setup_start >= entry + len(image) + len(padding),
                f"caller span overlaps the connection-slot index image at {pc:#x}")
        protected.append((setup_start, setup + raw + resumed))
        calls.append({"caller": caller, "site": hex(pc), "bytes": raw.hex(),
                      "displacement": entry - pc,
                      "encoded_displacement": entry - (continuation if isa == "x86_64" else pc),
                      "continuation": hex(continuation),
                      "continuation_bytes": resumed.hex(), "setup_bytes": setup.hex()})
    check_ranges(data, regions, relocations, protected, page)
    return {"entry": hex(entry), "format": label, "page_size": page,
            "image_sha256": digest, "calls": calls, "retire_sites": retire_sites,
            "fetch_sites": [list(site) for site in fetch_sites], "terminal_padding": padding.hex()}

PROFILES = {
    "linux-x86_64": "linuxX86", "windows-x86_64": "windowsX86", "macos-x86_64": "macosX86",
    "linux-arm64": "linuxArm", "windows-arm64": "windowsArm", "macos-arm64": "macosArm",
    "linux-riscv64": "linuxRV",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--objdump", type=Path, required=True)
    parser.add_argument("--artifact-root", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--manifest-sha256", required=True)
    args = parser.parse_args()
    manifest_bytes = args.manifest.read_bytes()
    require(hashlib.sha256(manifest_bytes).hexdigest() == args.manifest_sha256, "artifact manifest digest changed")
    manifest = json.loads(manifest_bytes)
    require(manifest["build_class"] == "development", "expected a development build")
    require(hashlib.sha256(args.objdump.read_bytes()).hexdigest() == manifest["tools"]["llvm-objdump"],
            "LLVM objdump digest changed")
    require(set(manifest["artifacts"]) == set(PROFILES), "expected all seven profiles")

    def registration(path, profile):
        source = path / "Registration.lean"
        source.write_text(
            "import Expected.QuicConnIndexCall\n"
            "import Expected.QuicConnIndexContract\n"
            "open Quic.ConnIndex.Registered\n"
            f"def p : Quic.Put24.Contract.Profile := .{profile}\n"
            "#eval ((linkedEntry p).toNat, (image p).map UInt8.toNat,\n"
            "  (incoming p).map (fun s => (s.offset, s.call.map UInt8.toNat, s.continuation.map UInt8.toNat)),\n"
            "  ((trace p ⟨0, 0, 0, 0, 0, 0⟩).map fun item => item.1.toNat),\n"
            "  fetchSites p, (fetchPadding p).map UInt8.toNat, (setup p).map UInt8.toNat)\n"
        )
        result = subprocess.check_output([args.lean, source], text=True)
        return ast.literal_eval(result)


    proofs = {}
    with tempfile.TemporaryDirectory(prefix="conn-index-registration-") as directory:
        temporary = Path(directory)
        for target, profile in PROFILES.items():
            metadata = manifest["artifacts"][target]
            artifact = args.artifact_root / metadata["path"]
            require(artifact.stat().st_size == metadata["size"], f"{target} size changed")
            require(hashlib.sha256(artifact.read_bytes()).hexdigest() == metadata["sha256"],
                    f"{target} digest changed")
            entry, image, incoming, retire_sites, fetch_sites, padding, setup = registration(temporary, profile)
            body = bytes(image)
            proofs[target] = check(args.objdump, artifact, target, body, hashlib.sha256(body).hexdigest(),
                                   entry, incoming, retire_sites, fetch_sites, bytes(padding), bytes(setup))
    print(json.dumps({"source_commit": manifest["source_commit"], "bindings": proofs}, indent=2))


if __name__ == "__main__":
    main()

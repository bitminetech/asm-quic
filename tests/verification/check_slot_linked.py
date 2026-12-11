"""Check the registered QUIC slot leaf and both callers in all development runners."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from check_conn_at_linked import CALL, CALL_LENGTH, PROFILES, RUNNER, direct_target, encoded_bytes
from check_linked_leaf import macho, module, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS

SYMBOL = "quic_slot"
CALLERS = ["quic_conn", "quic_stream"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def disassemble(objdump, artifact, isa, entry, size):
    symbols, instructions, edges = {}, {}, []
    caller = ""
    code = subprocess.check_output([objdump, "-d", artifact], text=True)
    for line in code.splitlines():
        if label := LABEL.fullmatch(line):
            caller = label[2]
            if caller in (SYMBOL, *CALLERS):
                require(caller not in symbols, f"duplicate symbol {caller}")
                symbols[caller] = int(label[1], 16)
        if not (match := INSTRUCTION.fullmatch(line)):
            continue
        pc, encoding, disassembly = int(match[1], 16), match[2].strip(), match[3].strip()
        raw = bytes.fromhex(encoding) if " " in encoding else encoded_bytes(encoding, isa)
        instructions[pc] = raw
        mnemonic, _, operand = disassembly.partition("\t")
        if not BRANCHES[isa].fullmatch(mnemonic):
            continue
        if not (target := TARGET_ADDRESS.search(operand)):
            continue
        destination = int(target[1], 16)
        if entry <= destination < entry + size and not entry <= pc < entry + size:
            require(mnemonic == CALL[isa] and destination == direct_target(isa, pc, raw) == entry,
                    f"unexpected incoming edge at {pc:#x}")
            edges.append((caller, pc, raw))
    require(symbols.get(SYMBOL) == entry, "linked leaf entry differs from the registration")
    require([caller for caller, _, _ in edges] == CALLERS, "incoming roster differs from the registration")
    return symbols, instructions, edges


def span(steps, start, size):
    result = bytearray()
    while len(result) < size:
        pc = start + len(result)
        require(pc in steps, f"missing instruction at {pc:#x}")
        result.extend(steps[pc])
    require(len(result) == size, f"span at {start:#x} ends inside an instruction")
    return bytes(result)


def native_mapping(objdump, artifact, target, image):
    os_name, isa = target.split("-")
    raw = artifact.read_bytes()
    if os_name == "macos":
        macho(artifact, image, SYMBOL, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        regions, relocations = macho_ranges(raw, objdump, artifact)
        return raw, regions, relocations, 16384 if isa == "arm64" else 4096
    with tempfile.TemporaryDirectory(prefix="slot-image-") as directory:
        leaf = Path(directory) / "slot.bin"
        leaf.write_bytes(image)
        if os_name == "linux":
            elf = module(RUNNER / "check_put16_arm64_image.py", "leaf_elf")
            elf.check(artifact, leaf, digest(image), SYMBOL, len(image), 0, len(image),
                      {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa])
            regions, relocations = elf_ranges(raw, isa)
        else:
            pe = module(RUNNER / "check_put16_arm64_pe.py", "leaf_pe")
            pe.check_image(artifact, leaf, digest(image), SYMBOL, {"x86_64": 0x8664, "arm64": 0xaa64}[isa])
            regions, relocations = pe_ranges(raw)
    return raw, regions, relocations, 4096


def check(objdump, artifact, target, entry, image, sites, granules, incoming):
    isa = target.split("-")[1]
    symbols, steps, edges = disassemble(objdump, artifact, isa, entry, len(image))
    require(span(steps, entry, len(image)) == image, "linked slot leaf differs from the registration")
    require([(pc - entry, len(raw)) for pc, raw in sorted(steps.items()) if entry <= pc < entry + len(image)]
            == sites, "linked retirement sites differ from the registration")
    require(max(off + width for off, width in granules) == len(image),
            "registered fetch granules differ from the image extent")
    protected, calls = [(entry, image)], []
    for (name, pc, call), (offset, setup, expected_call, continuation) in zip(edges, incoming, strict=True):
        setup, continuation = bytes(setup), bytes(continuation)
        start = symbols[name]
        require(pc == entry + offset and pc - start == len(setup) and len(call) == CALL_LENGTH[isa],
                f"linked wrapper positions differ for {name}")
        code = setup + bytes(expected_call) + continuation
        require(span(steps, start, len(code)) == code, f"linked wrapper bytes differ for {name}")
        require(start >= entry + len(image) or start + len(code) <= entry, f"{name} overlaps the leaf")
        protected.append((start, code))
        calls.append({"name": name, "entry": hex(start), "call": hex(pc), "bytes": code.hex()})
    raw, regions, relocations, page = native_mapping(objdump, artifact, target, image)
    check_ranges(raw, regions, relocations, protected, page)
    return {"entry": hex(entry), "leaf_sha256": digest(image), "retired_sites": sites,
            "fetch_granules": granules, "calls": calls, "page_size": page}


def registration(lean, profile):
    with tempfile.TemporaryDirectory(prefix="quic-slot-registration-") as directory:
        source = Path(directory) / "Registration.lean"
        source.write_text(
            "import Expected.QuicSlotImages\n"
            "open Quic.Slot.Registered\n"
            f"def p : Quic.Put24.Contract.Profile := .{profile}\n"
            "#eval ((linkedEntry p).toNat, (image p).map UInt8.toNat, retireSites p,\n"
            "  (retireSites p).flatMap (fun (off, width) => fetchGranules p off width),\n"
            "  (incoming p).map (fun s => (s.offset, s.setup.map UInt8.toNat,\n"
            "    s.call.map UInt8.toNat, s.continuation.map UInt8.toNat)))\n"
        )
        return ast.literal_eval(subprocess.check_output([lean, source], text=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--objdump", type=Path, required=True)
    parser.add_argument("--artifact-root", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--manifest-sha256", required=True)
    args = parser.parse_args()
    manifest_bytes = args.manifest.read_bytes()
    require(digest(manifest_bytes) == args.manifest_sha256, "artifact manifest digest changed")
    manifest = json.loads(manifest_bytes)
    require(manifest["build_class"] == "development", "expected a development build")
    require(manifest["tools"]["llvm-objdump"] == digest(args.objdump.read_bytes()), "objdump digest changed")
    require(set(manifest["artifacts"]) == set(PROFILES), "expected all seven profiles")
    bindings = {}
    for target, profile in PROFILES.items():
        metadata = manifest["artifacts"][target]
        artifact = args.artifact_root / metadata["path"]
        require(artifact.stat().st_size == metadata["size"], f"{target} size changed")
        require(digest(artifact.read_bytes()) == metadata["sha256"], f"{target} digest changed")
        entry, image, sites, granules, incoming = registration(args.lean, profile)
        bindings[target] = check(args.objdump, artifact, target, entry, bytes(image), sites, granules, incoming)
    print(json.dumps({"source_commit": manifest["source_commit"], "bindings": bindings}, indent=2))


if __name__ == "__main__":
    main()

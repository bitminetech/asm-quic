"""Verify the exact admission gate, its ring call, and packet-builder call sites."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from check_linked_leaf import require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "runner"))
from check_rd24_linked import direct_target, encoded_bytes  # noqa: E402

GATE = "quic_may_elicit"
RING = "quic_ring_free"
CALLERS = Counter(quic_frames_out=2, quic_app_frames=5, quic_stream_out=3, quic_stream_frame=1)
CALL_OFFSET = {"x86_64": 33, "arm64": 24, "riscv64": 16}
CALL_OPCODE = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}
CALL_SIZE = {"x86_64": 5, "arm64": 4, "riscv64": 4}


def disassemble(objdump, artifact, isa):
    lines = subprocess.check_output([objdump, "-d", str(artifact)], text=True).splitlines()
    symbols = {}
    instructions = {}
    branches = []
    caller = ""
    for line in lines:
        if label := LABEL.fullmatch(line):
            caller = label[2]
            if caller in (GATE, RING):
                require(caller not in symbols, f"duplicate {caller} symbol")
                symbols[caller] = int(label[1], 16)
            continue
        if not (record := INSTRUCTION.fullmatch(line)):
            continue
        pc = int(record[1], 16)
        encoding = record[2].strip()
        raw = bytes.fromhex(encoding) if " " in encoding else encoded_bytes(encoding, isa)
        mnemonic, _, operands = record[3].strip().partition("\t")
        instructions[pc] = raw
        if (BRANCHES[isa].fullmatch(mnemonic) and (target := TARGET_ADDRESS.search(operands))):
            branches.append((caller, pc, mnemonic, int(target[1], 16)))
    require(set(symbols) == {GATE, RING}, "missing admission or ring symbol")
    return symbols, instructions, branches


def image_at(instructions, start, size):
    data = bytearray()
    while len(data) < size:
        pc = start + len(data)
        require(pc in instructions, f"missing decoded instruction at {pc:#x}")
        data.extend(instructions[pc])
    require(len(data) == size, "image ends within an instruction")
    return bytes(data)


def check(objdump, artifact, target, gate, ring):
    os_name, isa = target.split("-")
    symbols, instructions, branches = disassemble(objdump, artifact, isa)
    start, ring_start = symbols[GATE], symbols[RING]
    require(isa == "x86_64" or start % 4 == ring_start % 4 == 0, "bad instruction alignment")
    actual_gate = image_at(instructions, start, len(gate))
    require(image_at(instructions, ring_start, len(ring)) == ring, "ring body differs from seal")
    offset = CALL_OFFSET[isa]
    continuation = start + offset + CALL_SIZE[isa]
    call_site = start + offset
    require(actual_gate[:offset] == gate[:offset] and
            actual_gate[continuation - start:] == gate[continuation - start:],
            "admission code differs from seal outside the call displacement")
    require(direct_target(isa, call_site, instructions[call_site]) == ring_start,
            "encoded admission call targets a different body")
    incoming = []
    ring_edges = []
    protected = [(start, actual_gate), (ring_start, ring)]
    if isa == "riscv64":
        for address in (start + len(gate), ring_start + len(ring)):
            require(instructions.get(address) == bytes.fromhex("13000000"), "RV terminal pad differs")
            protected.append((address, bytes.fromhex("1300")))
    for caller, pc, mnemonic, destination in branches:
        is_gate = start <= destination < start + len(gate)
        is_ring = ring_start <= destination < ring_start + len(ring)
        if start <= pc < start + len(gate):
            require(pc == call_site and is_ring, "unexpected branch in admission body")
        if not (is_gate or is_ring):
            continue
        entry = start if is_gate else ring_start
        raw = instructions[pc]
        require(mnemonic == CALL_OPCODE[isa] and destination == entry == direct_target(isa, pc, raw),
                f"invalid direct edge at {pc:#x}")
        resume = pc + len(raw)
        require(resume in instructions, f"missing return continuation at {resume:#x}")
        protected.extend([(pc, raw), (resume, instructions[resume])])
        edge = {"caller": caller, "site": hex(pc), "bytes": raw.hex(),
                "displacement": destination - pc, "continuation": hex(resume),
                "continuation_bytes": instructions[resume].hex()}
        (incoming if is_gate else ring_edges).append(edge)
    require(Counter(edge["caller"] for edge in incoming) == CALLERS, "wrong admission caller roster")
    require(len(ring_edges) == 1 and ring_edges[0]["caller"] == GATE and
            ring_edges[0]["site"] == hex(call_site), "wrong ring caller roster")
    data = artifact.read_bytes()
    if os_name == "linux":
        regions, relocations = elf_ranges(data, isa)
    elif os_name == "windows":
        regions, relocations = pe_ranges(data)
    else:
        regions, relocations = macho_ranges(data, objdump, artifact)
    page = 16384 if target == "macos-arm64" else 4096
    check_ranges(data, regions, relocations, protected, page)
    return {"entry": hex(start), "ring_entry": hex(ring_start), "incoming": incoming,
            "ring_call": ring_edges[0], "body_sha256": hashlib.sha256(actual_gate).hexdigest()}


def main():
    root, objdump, manifest_path, gate_dir, ring_dir = map(Path, sys.argv[1:])
    manifest = json.loads(manifest_path.read_bytes())
    require(manifest["source_commit"] == "f3862f3819d8560c271b80f29018b490581d7037",
            "unexpected assembly revision")
    require(hashlib.sha256(objdump.read_bytes()).hexdigest() == manifest["tools"]["llvm-objdump"],
            "unexpected disassembler")
    expected_profiles = {f"{system}-{isa}" for system in ("linux", "macos", "windows")
                         for isa in ("x86_64", "arm64")} | {"linux-riscv64"}
    require(set(manifest["artifacts"]) == expected_profiles, "missing artifact profile")
    report = {}
    for profile, spec in manifest["artifacts"].items():
        artifact = root / spec["path"]
        require(hashlib.sha256(artifact.read_bytes()).hexdigest() == spec["sha256"], "runner hash mismatch")
        isa = profile.split("-")[1]
        report[profile] = check(str(objdump), artifact, profile, (gate_dir / f"{isa}.bin").read_bytes(),
                                (ring_dir / f"{isa}.bin").read_bytes())
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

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


# The adapter's pre-call instructions build the five pointer arguments.
# One pair of caller-owned slots per frame holds needs_ref and the output.
FRAMES = {
    "quic_frames_out": ("frames", [1, 0]),
    "quic_app_frames": ("app", [1, 0, 1, 1, 1]),
    "quic_stream_out": ("app", [1, 1, 1]),
    "quic_stream_frame": ("stream", [1]),
}
ADAPTERS = {
    "x86_64": {
        "frames": ("48c7442470{needs}0000004889df498b76204883c628498b56304883c200488d4c24704c8d442478",
                   "488b442478"),
        "app": ("48c7442450{needs}0000004889df498b76204883c628498b56304883c200488d4c24504c8d442458",
                "488b442458"),
        "out": ("48c7442430{needs}0000004889df498d7628488d542470488d4c24304c8d442438", "488b442438"),
        "stream": ("48c7442470{needs}000000498b7d204c01ff488d7328498d5528488d4c24704c8d442478", "488b442478"),
    },
    "arm64": {
        "frames": ("{needs}0080d2e92b00f9e00313aae1a2009142030091e3430191e4630191", "e02f40f9"),
        "app": ("{needs}0080d2e91b00f9e00313aae1a2009142030091e3c30091e4e30091", "e01f40f9"),
        "stream": ("{needs}0080d2e93b00f9e00313aae1a2009142030091e3c30191e4e30191", "e03f40f9"),
    },
    "riscv64": {
        "frames": ("{needs}4296e1268593858a0262869401b801", "2e65"),
        "app": ("{needs}4216f1268593858a02628614113811", "2a75"),
        "stream": ("{needs}4296f1268593858a0262869411b811", "2e75"),
    },
}
NEEDS_REF_ENCODING = {"x86_64": ["00", "01"], "arm64": ["09", "29"], "riscv64": ["81", "85"]}

SEALED_IMAGES = {
    "x86_64": ("f3b1ec84cd4898b4b3711669720242df0a1ba567deeb4ae19b013cabed7aec2e",
               "6fb1e16b0d8c20978d17fbfa17d88e132434168117f1592f0ded1ca0aa07bea9"),
    "arm64": ("f4e49128cb6097f2c4af6f1b56f19919466d3eb2f9d20d3ecded78cbe0fd0ec0",
              "6e5c3527ad5c302a05fb18205ecd873769f00329cc8bd4a02195b85d0ca097ee"),
    "riscv64": ("7d301939ba349553d193f1fb28cd659cd6846a277d838c1866bd83e9de9f44d9",
                "2c95801a2e7026894d78ddb7ef3a19dee9e0e5fd96c2a55388dea678deb67b53"),
}

def check_adapters(incoming, isa, instructions, protected):
    by_caller = {name: [] for name in FRAMES}
    for edge in incoming:
        by_caller[edge["caller"]].append(edge)
    for caller, edges in by_caller.items():
        frame, flags = FRAMES[caller]
        if caller in ("quic_stream_out", "quic_app_frames") and isa == "x86_64":
            frame = "out"
        setup, load = ADAPTERS[isa][frame]
        for edge, flag in zip(sorted(edges, key=lambda edge: int(edge["site"], 16)), flags):
            pc = int(edge["site"], 16)
            resume = int(edge["continuation"], 16)
            prelude = bytes.fromhex(setup.format(needs=NEEDS_REF_ENCODING[isa][flag]))
            output_load = bytes.fromhex(load)
            begin = pc - len(prelude)
            require(image_at(instructions, begin, len(prelude)) == prelude,
                    f"wrong pointer preparation in {caller} at {pc:#x}")
            require(instructions[resume] == output_load,
                    f"wrong Boolean output reload in {caller} at {resume:#x}")
            protected.extend([(begin, prelude), (resume, output_load)])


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
    check_adapters(incoming, isa, instructions, protected)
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
    raw_manifest = manifest_path.read_bytes()
    require(hashlib.sha256(raw_manifest).hexdigest() ==
            "77dccf153c15f9fc0d15538bf32c3edbc73a387dc8edf5c30c6396f7bac2d16a",
            "unexpected runner manifest")
    manifest = json.loads(raw_manifest)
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
        gate = (gate_dir / f"{isa}.bin").read_bytes()
        ring = (ring_dir / f"{isa}.bin").read_bytes()
        require(tuple(hashlib.sha256(image).hexdigest() for image in (gate, ring)) == SEALED_IMAGES[isa],
                "unexpected admission or ring image")
        report[profile] = check(str(objdump), artifact, profile, gate, ring)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

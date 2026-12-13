"""Check quic_conn_find against the sealed development runners and Lean registrations."""

import argparse
import ast
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_conn_at_linked import PROFILES
from check_linked_leaf import require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "runner"))
from check_rd24_linked import direct_target, encoded_bytes


SYMBOL = "quic_conn_find"
CALL_MNEMONICS = {"x86_64": {"call", "callq"}, "arm64": {"bl"}, "riscv64": {"jal"}}
RETURN_MNEMONICS = {"x86_64": {"ret", "retq"}, "arm64": {"ret"}, "riscv64": {"ret", "c.jr"}}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def registration(lean, source, profile):
    source.write_text(
        "import Expected.QuicConnFindImages\n"
        "open Quic.ConnFind.Registered\n"
        f"def p : Quic.Put24.Contract.Profile := .{profile}\n"
        "#eval ((linkedEntry p).toNat, (image p).map UInt8.toNat, sites p,\n"
        "  (incoming p).map fun c => (c.displacement, c.setup.map UInt8.toNat,\n"
        "    c.call.map UInt8.toNat, c.continuation.map UInt8.toNat))\n"
    )
    return ast.literal_eval(subprocess.check_output([lean, source], text=True))


def parse(objdump, artifact, isa):
    text = subprocess.check_output([objdump, "-d", artifact], text=True)
    symbols, instructions = {}, {}
    function = ""
    for line in text.splitlines():
        if label := LABEL.fullmatch(line):
            function = label[2]
            symbols.setdefault(function, []).append(int(label[1], 16))
        elif match := INSTRUCTION.fullmatch(line):
            pc, raw, assembly = int(match[1], 16), match[2].strip(), match[3].strip()
            code = bytes.fromhex(raw) if " " in raw else encoded_bytes(raw, isa)
            mnemonic, _, operands = assembly.partition("\t")
            target_match = TARGET_ADDRESS.search(operands) if BRANCHES[isa].fullmatch(mnemonic) else None
            target = int(target_match[1], 16) if target_match else None
            instructions[pc] = (function, code, mnemonic, target)
    return symbols, instructions


def check(objdump, artifact, target, reg, data):
    os_name, isa = target.split("-")
    entry, body_raw, sites, incoming = reg
    body = bytes(body_raw)
    padding = bytes([0x01, 0x00]) if isa == "riscv64" else b""
    symbols, instructions = parse(objdump, artifact, isa)
    require(symbols.get(SYMBOL) == [entry], f"unexpected {SYMBOL} symbol")
    require(isa == "x86_64" or entry % 4 == 0, "misaligned instruction image")

    sites_by_pc = {entry + offset: width for offset, width in sites}
    observed = [pc for pc in instructions if entry <= pc < entry + len(body)]
    require(observed == list(sites_by_pc), "instruction coverage differs from the registration")
    expect_end = entry
    branches = []
    for pc, width in sites_by_pc.items():
        _, code, mnemonic, branch = instructions[pc]
        require(pc == expect_end and len(code) == width, f"invalid instruction extent at {pc:#x}")
        require(body[pc - entry:pc - entry + width] == code, f"image differs at {pc:#x}")
        require(mnemonic not in CALL_MNEMONICS[isa], f"unexpected nested call at {pc:#x}")
        if branch is not None:
            require(branch in sites_by_pc, f"branch leaves the leaf at {pc:#x}")
            branches.append((pc - entry, branch - entry))
        if BRANCHES[isa].fullmatch(mnemonic):
            require(branch is not None, f"unresolved branch at {pc:#x}")
        expect_end += width
    require(expect_end == entry + len(body), "image ends beyond the decoded function")
    require(instructions[observed[-1]][2] in RETURN_MNEMONICS[isa], "missing final return")

    callers = []
    for pc, (function, raw, mnemonic, branch) in instructions.items():
        if pc in sites_by_pc or branch is None or not entry <= branch < expect_end:
            continue
        require(mnemonic in CALL_MNEMONICS[isa] and branch == direct_target(isa, pc, raw) == entry,
                f"invalid incoming edge at {pc:#x}")
        callers.append((function, pc, raw))
    require(Counter(name for name, _, _ in callers) == {"quic_on_datagram": 5}, "unexpected callers")

    caller_instructions = [pc for pc, instruction in instructions.items()
                           if instruction[0] == "quic_on_datagram"]
    protected = [(entry, body + padding)]
    for (_, pc, raw), (delta, setup, call, continuation) in zip(callers, incoming, strict=True):
        require(pc == entry + delta and raw == bytes(call), f"call differs at {pc:#x}")
        caller_bytes = bytes(setup + call + continuation)
        position = caller_instructions.index(pc)
        require(position >= 32, f"missing caller predecessors at {pc:#x}")
        predecessor = caller_instructions[position - 32:position]
        caller_start = pc - len(setup)
        require(predecessor[0] == caller_start and
                b"".join(instructions[address][1] for address in predecessor) == bytes(setup),
                f"caller predecessors differ at {pc:#x}")
        require(instructions.get(pc + len(raw), (None, None))[:2] ==
                ("quic_on_datagram", bytes(continuation)),
                f"continuation differs at {pc:#x}")
        require(caller_start >= expect_end + len(padding) or caller_start + len(caller_bytes) <= entry,
                f"caller window overlaps the leaf at {pc:#x}")
        protected.append((caller_start, caller_bytes))

    if os_name == "linux":
        regions, relocations = elf_ranges(data, isa)
    elif os_name == "macos":
        regions, relocations = macho_ranges(data, objdump, artifact)
    else:
        regions, relocations = pe_ranges(data)
    check_ranges(data, regions, relocations, protected, 16384 if target == "macos-arm64" else 4096)
    return {"entry": hex(entry), "image_sha256": sha256(body), "branches": branches,
            "calls": [hex(pc) for _, pc, _ in callers], "terminal_padding": padding.hex()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--objdump", type=Path, required=True)
    parser.add_argument("--artifact-root", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--manifest-sha256", required=True)
    args = parser.parse_args()
    content = args.manifest.read_bytes()
    require(sha256(content) == args.manifest_sha256, "artifact manifest digest changed")
    manifest = json.loads(content)
    require(manifest["build_class"] == "development", "expected a development build")
    require(set(manifest["artifacts"]) == set(PROFILES), "expected the seven profiles")
    require(sha256(args.objdump.read_bytes()) == manifest["tools"]["llvm-objdump"], "decoder digest changed")
    results = {}
    with tempfile.TemporaryDirectory(prefix="quic-conn-find-") as directory:
        source = Path(directory) / "Registration.lean"
        for target, profile in PROFILES.items():
            metadata = manifest["artifacts"][target]
            artifact = args.artifact_root / metadata["path"]
            data = artifact.read_bytes()
            require(len(data) == metadata["size"] and sha256(data) == metadata["sha256"],
                    f"artifact changed for {target}")
            results[target] = check(args.objdump, artifact, target, registration(args.lean, source, profile), data)
    print(json.dumps({"source_commit": manifest["source_commit"], "bindings": results}, indent=2))


if __name__ == "__main__":
    main()

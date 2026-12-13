"""Bind the registered original DCID lookup images to the development runners."""

import argparse
import ast
import json
from pathlib import Path
import subprocess
import tempfile

from check_conn_find_linked import (
    BRANCHES,
    CALL_MNEMONICS,
    PROFILES,
    RETURN_MNEMONICS,
    check_ranges,
    direct_target,
    elf_ranges,
    macho_ranges,
    parse,
    pe_ranges,
    require,
    sha256,
)

SYMBOL = "quic_conn_find_odcid"


def registration(lean, source, profile):
    source.write_text(
        "import Expected.QuicConnFindODCIDTrace\n"
        "open Quic.ConnFindODCID.Registered\n"
        f"def p : Quic.Put24.Contract.Profile := .{profile}\n"
        "#eval let c := inbound p\n"
        "      (c.entry.toNat, c.call.toNat, (image p).map UInt8.toNat,\n"
        "       instructionWidths p, c.setup.map UInt8.toNat,\n"
        "       c.opcode.map UInt8.toNat, c.successors.map UInt8.toNat)\n"
    )
    return ast.literal_eval(subprocess.check_output([lean, source], text=True))


def check(objdump, artifact, target, registered, data):
    os_name, isa = target.split("-")
    entry, call_pc, image, sites, setup, call, successors = registered
    body = bytes(image)
    end = entry + len(body)
    symbols, instructions = parse(objdump, artifact, isa)
    require(symbols.get(SYMBOL) == [entry], f"unexpected {SYMBOL} symbol")
    require(isa == "x86_64" or entry % 4 == 0, "misaligned function entry")

    expected = {entry + offset: width for offset, width in sites}
    observed = [pc for pc in instructions if entry <= pc < end]
    require(observed == list(expected), "unexpected instruction boundaries")
    cursor = entry
    branches = []
    for pc, width in expected.items():
        _, encoding, mnemonic, branch = instructions[pc]
        require(pc == cursor and width == len(encoding), f"wrong extent at {pc:#x}")
        require(isa != "riscv64" or width == 4, f"compressed instruction at {pc:#x}")
        require(encoding == body[pc-entry:pc-entry+width], f"wrong bytes at {pc:#x}")
        require(mnemonic not in CALL_MNEMONICS[isa], f"unexpected call at {pc:#x}")
        if BRANCHES[isa].fullmatch(mnemonic):
            require(branch in expected, f"branch leaves the leaf at {pc:#x}")
            branches.append([pc-entry, branch-entry])
        cursor += width
    require(cursor == end, "unclaimed byte at the end of the leaf")
    require(instructions[observed[-1]][2] in RETURN_MNEMONICS[isa], "missing final return")

    callers = []
    for pc, (function, encoding, mnemonic, branch) in instructions.items():
        if pc in expected or branch is None or not entry <= branch < end:
            continue
        require(mnemonic in CALL_MNEMONICS[isa] and entry == branch == direct_target(isa, pc, encoding),
                f"unexpected edge at {pc:#x}")
        callers.append((function, pc, encoding))
    require(callers == [("quic_on_datagram", call_pc, bytes(call))], "unexpected linked caller")

    if os_name == "linux":
        regions, relocations = elf_ranges(data, isa)
    elif os_name == "macos":
        regions, relocations = macho_ranges(data, objdump, artifact)
    else:
        regions, relocations = pe_ranges(data)
    protected = [(entry, body), (call_pc-len(setup), bytes(setup+call+successors))]
    check_ranges(data, regions, relocations, protected, 16384 if target == "macos-arm64" else 4096)
    return {"entry": hex(entry), "image_sha256": sha256(body), "call": hex(call_pc),
            "branches": branches}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--objdump", type=Path, required=True)
    parser.add_argument("--artifact-root", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--manifest-sha256", required=True)
    args = parser.parse_args()
    manifest_data = args.manifest.read_bytes()
    require(sha256(manifest_data) == args.manifest_sha256, "wrong manifest hash")
    manifest = json.loads(manifest_data)
    require(manifest["build_class"] == "development", "expected development runners")
    require(set(manifest["artifacts"]) == set(PROFILES), "missing linked profile")
    require(sha256(args.objdump.read_bytes()) == manifest["tools"]["llvm-objdump"], "wrong decoder hash")

    results = {}
    with tempfile.TemporaryDirectory(prefix="quic-conn-find-odcid-") as work:
        source = Path(work) / "Registration.lean"
        for target, profile in PROFILES.items():
            spec = manifest["artifacts"][target]
            artifact = args.artifact_root / spec["path"]
            data = artifact.read_bytes()
            require(len(data) == spec["size"] and sha256(data) == spec["sha256"],
                    f"wrong linked artifact for {target}")
            registered = registration(args.lean, source, profile)
            results[target] = check(args.objdump, artifact, target, registered, data)
    print(json.dumps({"source_commit": manifest["source_commit"], "bindings": results}, indent=2))


if __name__ == "__main__":
    main()

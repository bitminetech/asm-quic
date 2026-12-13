#!/usr/bin/env python3
"""Bind the incoming TLS append proofs to both reachable linked bodies."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from check_linked_leaf import direct_target, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS


def digest(data):
    return hashlib.sha256(data).hexdigest()


def instruction_bytes(raw, isa):
    if isa == "x86_64" or " " in raw:
        return bytes.fromhex(raw)
    return int(raw, 16).to_bytes(len(raw) // 2, "little")


def call_target(isa, pc, data):
    return direct_target(isa, pc, (data if isa == "x86_64" else data[::-1]).hex())


def jump_target(isa, pc, data):
    # Reuse the ISA's displacement decoder after checking the non-link opcode
    # and replacing it with the corresponding displacement-identical call.
    word = int.from_bytes(data, "little")
    if isa == "x86_64":
        require(len(data) == 5 and data[0] == 0xE9, "expected x86-64 near jump")
        linked = bytes([0xE8]) + data[1:]
    elif isa == "arm64":
        require(len(data) == 4 and word >> 26 == 5, "expected AArch64 B")
        linked = (word | 0x80000000).to_bytes(4, "little")
    else:
        require(len(data) == 4 and word & 0xFFF == 0x06F, "expected RV64 JAL x0")
        linked = (word | 0x80).to_bytes(4, "little")
    return call_target(isa, pc, linked)


def disassemble(objdump, artifact, isa, wrapper, leaf, head, body):
    label, symbols, code = "", {}, {}
    edges = {"wrapper": [], "leaf": []}
    call_mnemonic = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}[isa]
    jump_mnemonic = {"x86_64": "jmp", "arm64": "b", "riscv64": "j"}[isa]
    for line in subprocess.check_output([objdump, "-d", artifact], text=True).splitlines():
        if item := LABEL.fullmatch(line):
            label = item[2]
            symbols.setdefault(label, []).append(int(item[1], 16))
            continue
        if not (item := INSTRUCTION.fullmatch(line)):
            continue
        site, raw, asm = int(item[1], 16), item[2].strip(), item[3].strip()
        raw = instruction_bytes(raw, isa)
        code[site] = raw
        mnemonic, _, operands = asm.partition("\t")
        operand = TARGET_ADDRESS.search(operands) if BRANCHES[isa].fullmatch(mnemonic) else None
        target = int(operand[1], 16) if operand else None
        if target is None:
            continue
        if leaf <= site < leaf + len(body):
            require(leaf <= target < leaf + len(body), "callee has an external direct edge")
            continue
        if wrapper <= target < wrapper + len(head):
            require(mnemonic == call_mnemonic and call_target(isa, site, raw) == target == wrapper,
                    "unregistered direct entry into wrapper")
            edges["wrapper"].append((label, site, raw))
        if leaf <= target < leaf + len(body):
            if site == wrapper:
                require(mnemonic == jump_mnemonic and jump_target(isa, site, raw) == target == leaf,
                        "wrapper tail branch differs")
            else:
                require(mnemonic == call_mnemonic and call_target(isa, site, raw) == target == leaf,
                        "unregistered direct entry into callee")
            edges["leaf"].append((label, site, raw))

    def body_at(base, size):
        current, end = base, base + size
        chunks = []
        while current < end:
            require(current in code, f"disassembly gap at {current:#x}")
            chunks.append(code[current])
            current += len(code[current])
        return b"".join(chunks)

    require(symbols.get("quic_append_in") == [wrapper] and
            symbols.get("quic_tls_append") == [leaf], "linked symbol coordinates differ")
    require(body_at(wrapper, len(head)) == head and body_at(leaf, len(body)) == body,
            "objdump bytes differ from Lean images")
    require(Counter(name for name, _, _ in edges["wrapper"]) == {"quic_tls_message": 6},
            "wrapper caller roster differs")
    require(Counter(name for name, _, _ in edges["leaf"]) == {"quic_append_in": 1, "quic_crypto_out": 1},
            "callee caller roster differs")
    return edges, code


def check(evidence, replay):
    trusted = evidence / "trusted"
    manifest = json.loads((trusted / "artifacts-990577e/runners.json").read_text())
    audited = json.loads((evidence / "integration/quic-append-in-linked-990577e.json").read_text())
    objdump = evidence / "tools/llvm/bin/llvm-objdump"
    require(digest(objdump.read_bytes()) == manifest["tools"]["llvm-objdump"], "objdump identity differs")
    require(manifest["source_commit"] == "990577e03d11a868abdfbbe385223a014e98e429",
            "unexpected runner source revision")
    profiles = {}
    for line in (replay / "sites.txt").read_text().splitlines():
        profile, *coordinates = line.split()
        require(profile not in profiles and len(coordinates) == 9, "bad Lean registration coordinates")
        profiles[profile] = list(map(int, coordinates))
    require(set(profiles) == set(manifest["artifacts"]) == set(audited) and len(profiles) == 7,
            "unexpected runner profile roster")

    for profile, (wrapper, leaf, extra_call, *incoming) in profiles.items():
        os_name, isa = profile.split("-")
        record, audit = manifest["artifacts"][profile], audited[profile]
        artifact = evidence / record["path"]
        data = artifact.read_bytes()
        require(len(data) == record["size"] and digest(data) == record["sha256"] == audit["artifact_sha256"],
                f"{profile} runner identity differs")
        head = (replay / f"{profile}-wrapper.bin").read_bytes()
        body = (replay / f"{profile}-leaf.bin").read_bytes()
        sealed_head = (trusted / f"quic-append-in-images-990577e/{profile}.bin").read_bytes()
        sealed_leaf = (trusted / f"quic-tls-append-images-990577e/{profile}.bin").read_bytes()
        require(head == sealed_head == bytes.fromhex(audit["image"]) and digest(head) == audit["image_sha256"],
                f"{profile} wrapper bytes differ")
        require(len(audit["nested"]) == 1, f"{profile} unexpected nested roster")
        nested = audit["nested"][0]
        require(nested["tail"] and nested["callee"] == "quic_tls_append" and
                nested["site"] == wrapper == audit["entry"] and nested["target"] == leaf and
                nested["offset"] == leaf - wrapper and head == bytes.fromhex(nested["bytes"]),
                f"{profile} tail transfer coordinates differ")
        require(body == sealed_leaf and digest(body) == nested["image_sha256"] == nested["fetch_sha256"],
                f"{profile} callee bytes differ from the verified aligned image")
        require(incoming == [call["site"] for call in audit["calls"]] and
                [extra_call] == [call["site"] for call in nested["other_direct_calls"]],
                f"{profile} call coordinates differ")
        edges, decoded = disassemble(objdump, artifact, isa, wrapper, leaf, head, body)
        expected_edges = [(c["caller"], c["site"], bytes.fromhex(c["bytes"])) for c in audit["calls"]]
        require(sorted(edges["wrapper"]) == sorted(expected_edges), f"{profile} wrapper callers differ")
        require(sorted(edges["leaf"]) ==
                [("quic_append_in", wrapper, head),
                 ("quic_crypto_out", extra_call, bytes.fromhex(nested["other_direct_calls"][0]["bytes"]))],
                f"{profile} callee edges differ")
        require(nested["inherited_returns"] == [pc + len(raw) for _, pc, raw in expected_edges],
                f"{profile} inherited return coordinates differ")
        protected = [(wrapper, head), (leaf, body)]
        for call in audit["calls"] + nested["other_direct_calls"]:
            raw, pc = bytes.fromhex(call["bytes"]), call["site"]
            continuation = bytes.fromhex(call["continuation"])
            require(decoded[pc + len(raw)] == continuation, f"{profile} decoded continuation differs")
            protected.extend([(pc, raw), (pc + len(raw), continuation)])
            for setup_site, setup_hex in call["argument_setup"]:
                setup = bytes.fromhex(setup_hex)
                require(decoded.get(setup_site) == setup, f"{profile} decoded argument setup differs")
                protected.append((setup_site, setup))
        if os_name == "linux":
            regions, relocations = elf_ranges(data, isa)
        elif os_name == "macos":
            regions, relocations = macho_ranges(data, objdump, artifact)
        else:
            regions, relocations = pe_ranges(data)
        check_ranges(data, regions, relocations, protected, 16384 if profile == "macos-arm64" else 4096)
        print(f"PASS linked wrapper, callee, caller setup and six inherited continuations {profile}")


if __name__ == "__main__":
    check(*map(Path, sys.argv[1:]))

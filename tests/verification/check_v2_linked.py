"""Compare both linked decoder bodies and protect their call edges."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess

from check_linked_leaf import require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vget_baseline_linked import CALL, CALL_LENGTH, direct_target, encoded_bytes
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS

CALLERS = {"quic_frames": 4, "quic_v3": 1, "quic_frame_ack": 1, "quic_frame_new_cid": 1}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def disassemble(objdump, artifact, isa):
    caller, symbols, instructions = None, {}, {}
    for line in subprocess.check_output([objdump, "-d", artifact], text=True).splitlines():
        if label := LABEL.fullmatch(line):
            caller = label[2]
            if caller in ("quic_v2", "quic_vget"):
                require(caller not in symbols, "duplicate decoder symbol")
                symbols[caller] = int(label[1], 16)
        elif match := INSTRUCTION.fullmatch(line):
            site, encoding, assembly = int(match[1], 16), match[2].strip(), match[3].strip()
            raw = bytes.fromhex(encoding) if " " in encoding else encoded_bytes(encoding, isa)
            mnemonic, _, operands = assembly.partition("\t")
            edge = TARGET_ADDRESS.search(operands) if BRANCHES[isa].fullmatch(mnemonic) else None
            instructions[site] = (caller, raw, mnemonic, int(edge[1], 16) if edge else None)
    require(set(symbols) == {"quic_v2", "quic_vget"}, "absent decoder symbol")
    return symbols, instructions


def check(objdump, artifact, target, pair_image, leaf_image, harness=None):
    os_name, isa = target.split("-")
    symbols, instructions = disassemble(objdump, artifact, isa)
    pair, leaf = symbols["quic_v2"], symbols["quic_vget"]
    pair_end = pair + len(pair_image)
    ret = {"x86_64": ("ret", "retq"), "arm64": ("ret",), "riscv64": ("ret", "c.jr")}[isa]

    def exact_body(start, expected):
        body, sites = bytearray(), []
        while len(body) < len(expected):
            site = start + len(body)
            require(site in instructions, f"missing instruction at {site:#x}")
            sites.append(site)
            body.extend(instructions[site][1])
        require(body == expected, f"body at {start:#x} differs from its seal")
        return sites

    sites = exact_body(pair, pair_image)
    exact_body(leaf, leaf_image)
    require(sites and instructions[sites[-1]][2] in ret, "missing pair decoder return")
    data = artifact.read_bytes()
    if os_name == "linux":
        regions, relocations = elf_ranges(data, isa)
    elif os_name == "windows":
        regions, relocations = pe_ranges(data)
    else:
        regions, relocations = macho_ranges(data, objdump, artifact)
    page = 16384 if target == "macos-arm64" else 4096

    def fetch_padding(address):
        if isa != "riscv64":
            return b""
        offsets = [raw + address - base for base, count, raw, flags, _ in regions
                   if base <= address and address + 2 <= base + count and flags == "rx"]
        require(len(offsets) == 1, f"missing fetch padding backing at {address:#x}")
        return data[offsets[0]:offsets[0] + 2]

    pair_pad, leaf_pad = fetch_padding(pair_end), fetch_padding(leaf + len(leaf_image))
    require(isa != "riscv64" or leaf_pad.hex() == "1300", "callee fetch padding differs")
    protected = [(pair, pair_image + pair_pad), (leaf, leaf_image + leaf_pad)]

    def call(site, entry):
        caller, raw, opcode, branch = instructions[site]
        require(opcode == CALL[isa] and len(raw) == CALL_LENGTH[isa]
                and branch == direct_target(isa, site, raw) == entry,
                f"unexpected call at {site:#x}")
        resume = site + len(raw)
        require(resume in instructions, f"missing continuation at {resume:#x}")
        continuation = instructions[resume][1]
        protected.extend([(site, raw), (resume, continuation)])
        return {"caller": caller, "site": site, "bytes": raw.hex(), "entry": entry,
                "continuation": resume, "continuation_bytes": continuation.hex()}

    incoming, nested = [], []
    for site, (_, _, opcode, branch) in instructions.items():
        if pair <= site < pair_end:
            if opcode in ret:
                require(site == sites[-1], "unexpected early return")
            elif branch == leaf:
                nested.append(call(site, leaf))
            elif BRANCHES[isa].fullmatch(opcode):
                require(branch in sites and opcode != CALL[isa], f"unexpected branch at {site:#x}")
            else:
                require(opcode not in ("br", "blr", "jalr", "c.jalr", "c.jr"),
                        f"unexpected indirect transfer at {site:#x}")
        elif branch is not None and pair <= branch < pair_end:
            incoming.append(call(site, pair))
    require(Counter(edge["caller"] for edge in incoming) == CALLERS, "incoming caller roster differs")
    require(len(nested) == 2 and all(edge["caller"] == "quic_v2" for edge in nested),
            "nested call roster differs")
    check_ranges(data, regions, relocations, protected, page)
    record = {"target": target, "runner_sha256": sha(data), "page_size": page,
              "pair": {"address": pair, "sha256": sha(pair_image), "size": len(pair_image),
                       "padding": pair_pad.hex(), "retire_offsets": [a - pair for a in sites]},
              "leaf": {"address": leaf, "sha256": sha(leaf_image), "size": len(leaf_image),
                       "padding": leaf_pad.hex()},
              "incoming": incoming, "nested": nested}
    if harness:
        # Copy only the checked code, keeping the original relative addresses.
        start = min(pair, leaf)
        image = bytearray(max(address + len(raw) for address, raw in protected[:2]) - start)
        for address, raw in protected[:2]:
            offset = address - start
            image[offset:offset + len(raw)] = raw
        harness.write_bytes(image)
        record["harness"] = {"entry_offset": pair - start, "sha256": sha(image)}
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("objdump", type=Path)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("target")
    parser.add_argument("pair_image", type=Path)
    parser.add_argument("leaf_image", type=Path)
    parser.add_argument("--harness", type=Path)
    args = parser.parse_args()
    result = check(args.objdump, args.artifact, args.target, args.pair_image.read_bytes(),
                   args.leaf_image.read_bytes(), args.harness)
    print(json.dumps(result, sort_keys=True))

"""Check the seven linked quic_equal entries and the incoming direct and tail edges."""
import json
import subprocess
import sys
from pathlib import Path
from collections import Counter

from check_append_in_linked import call_target, jump_target, digest, instruction_bytes
from check_linked_leaf import require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import INSTRUCTION, LABEL, BRANCHES, TARGET_ADDRESS

REV = "a9e70b6d91d8ad93ff56689f778dd22e27629100"
HASH = "c18a7cd9f94064bf7e9d3feacec693bde0794b4aecbba99a8ac699b8f3210de9"


def measure(root, profile, record, objdump, *, expected=None):
    os, isa = profile.split("-")
    path = root / record["path"]
    data = path.read_bytes()
    require(digest(data) == record["sha256"] and len(data) == record["size"], "artifact mismatch")
    lines = subprocess.check_output([objdump, "-d", path], text=True).splitlines()
    entry, = [int(m[1], 16) for line in lines if (m := LABEL.fullmatch(line)) and m[2] == "quic_equal"]
    end = entry + (44 if isa == "riscv64" else 68)
    code, edges, sites, protected = {}, [], [], []
    label = ""
    for line in lines:
        if m := LABEL.fullmatch(line):
            label = m[2]
            continue
        if not (m := INSTRUCTION.fullmatch(line)):
            continue
        pc = int(m[1], 16)
        raw = instruction_bytes(m[2].strip(), isa)
        code[pc] = raw
        op, _, args = m[3].strip().partition("\t")
        branch = TARGET_ADDRESS.search(args) if BRANCHES[isa].fullmatch(op) else None
        target = int(branch[1], 16) if branch else None
        if entry <= pc < end:
            require(target is None or entry <= target < end, "unexpected external branch")
            sites.append([pc - entry, len(raw)])
        elif target is not None and entry <= target < end:
            require(target == entry, "unexpected interior entry")
            edges.append((label, pc, raw))
    image = b"".join(code[entry + i] for i, _ in sites)
    if expected is None:
        expected = (root / f"trusted/equal-images-2ec3069/{isa}.bin").read_bytes()
    require(len(image) == end - entry and image == expected, "checked equality image differs")
    protected.append((entry, image))
    require(Counter(label for label, _, _ in edges) ==
            Counter(["quic_on_fin", "quic_on_retry", "quic_packet_in", "quic_cid_is", "quic_bytes_is"]),
            f"{profile} caller roster differs {edges}")
    calls, tails = [], []
    for label, pc, raw in edges:
        protected.append((pc, raw))
        row = dict(caller=label, offset=pc-entry, call=list(raw))
        if label in ("quic_cid_is", "quic_bytes_is"):
            require(jump_target(isa, pc, raw) == entry, "wrong tail destination")
            tails.append(row)
        else:
            require(call_target(isa, pc, raw) == entry, "wrong direct destination")
            first = pc + len(raw)
            second = first + len(code[first])
            protected.extend([(first, code[first]), (second, code[second])])
            calls.append(dict(**row, first=list(code[first]), second=list(code[second])))
    if os == "linux":
        ranges, fixups = elf_ranges(data, isa)
    elif os == "macos":
        ranges, fixups = macho_ranges(data, objdump, path)
    else:
        ranges, fixups = pe_ranges(data)
    check_ranges(data, ranges, fixups, protected, 16384 if profile == "macos-arm64" else 4096)
    return dict(name=profile, entry=entry, image=list(image), sites=sites, calls=calls, tails=tails)


def main(root, model=None):
    src = (root / f"trusted/artifacts-{REV[:7]}/runners.json").read_bytes()
    require(digest(src) == HASH, "runner manifest mismatch")
    manifest = json.loads(src)
    require(manifest["source_commit"] == REV and len(manifest["artifacts"]) == 7, "wrong build")
    objdump = root / "tools/llvm/bin/llvm-objdump"
    require(digest(objdump.read_bytes()) == manifest["tools"]["llvm-objdump"], "wrong objdump")
    rows = [measure(root, p, r, objdump) for p, r in manifest["artifacts"].items()]
    if model is None:
        print(json.dumps(rows))
    else:
        lean = json.loads(model.read_text())
        require(len(lean) == 7, "expected seven Lean profiles")
        for row in rows:
            require(row in lean, f"Lean image, sites or edges differ for {row['name']}")
            print("PASS", row["name"], "image, instruction sites, three calls and two tails")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))

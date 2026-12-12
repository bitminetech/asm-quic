#!/usr/bin/env python3
"""Check the pinned receive-credit helper receipt against seven linked runners."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from check_linked_leaf import check_callers, direct_target, require

COMMIT = "704ff906faeabb751d616d3b6d2aabeabc36637b"
MANIFEST_SHA = "f44ada76df9bf7e4a6f9564abb9286b5e565bac538039bcf1434ef6577cf353b"
RECEIPT_SHA = "c42726986dad7b7bc841cc6e960aecc545173283628c875ac4bb3dfca1777fbf"
CALLERS = {"quic_on_stream_frame": 1, "quic_on_reset_stream": 1}
INSTRUCTION = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f ]+)\t(.+)$", re.MULTILINE)
BRANCH = re.compile(r"0x([0-9a-f]+) <quic_rx_limits(?:\+0x[0-9a-f]+)?>")


def pinned_json(path, digest):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, f"unexpected digest for {path}")
    return json.loads(data)


def decoded(objdump, artifact, symbol, arch):
    output = subprocess.check_output(
        [str(objdump), "-d", f"--disassemble-symbols={symbol}", str(artifact)], text=True
    )
    instructions = {}
    for site, raw, op in INSTRUCTION.findall(output):
        raw = raw.strip()
        if arch == "x86_64":
            encoding = bytes.fromhex(raw)
        else:
            encoding = int(raw, 16).to_bytes(len(raw) // 2, "little")
        instructions[int(site, 16)] = (encoding, op)
    return instructions


def check_profile(root, objdump, profile, manifest, receipt):
    arch = profile.split("-")[1]
    artifact_info = manifest["artifacts"][profile]
    artifact = root / artifact_info["path"]
    data = artifact.read_bytes()
    require(len(data) == artifact_info["size"], f"{profile} artifact extent")
    require(hashlib.sha256(data).hexdigest() == artifact_info["sha256"] == receipt["artifact_sha256"],
            f"{profile} artifact identity")

    entry, calls = check_callers(str(objdump), artifact, arch, CALLERS, "quic_rx_limits")
    base = int(entry, 16)
    require(base == receipt["entry"], f"{profile} entry")
    require(receipt["nested"] == [], f"{profile} receipt contains nested calls")
    for caller in CALLERS:
        require(calls[caller] == [hex(call["site"]) for call in receipt["calls"]
                                  if call["caller"] == caller], f"{profile} {caller} sites")

    instructions = decoded(objdump, artifact, "quic_rx_limits", arch)
    image_dir = root / "trusted/quic-rx-limits-images-704ff90"
    image_path = image_dir / f"{profile}.bin"
    image = image_path.read_bytes()
    require(image.hex() == receipt["image"] and hashlib.sha256(image).hexdigest() == receipt["image_sha256"],
            f"{profile} image identity")
    subprocess.run(
        [sys.executable, "-B", "-E", str(Path(__file__).with_name("check_linked_leaf.py")),
         "--manifest", str(root / "trusted/artifacts-704ff90/runners.json"),
         "--manifest-sha256", MANIFEST_SHA, "--artifact-root", str(root), "--target", profile,
         "--image", str(image_path), "--image-sha256", receipt["image_sha256"],
         "--symbol", "quic_rx_limits", "--objdump", str(objdump)],
        check=True, stdout=subprocess.PIPE, text=True,
    )
    require(image + bytes.fromhex(receipt["padding"]) == lean_image(arch),
            f"{profile} model image bytes")
    index = 0
    branches = []
    offsets = []
    while index < len(image):
        encoding, op = instructions[base + index]
        require(encoding == image[index:index + len(encoding)], f"{profile} leaf bytes at {index}")
        require(op.split()[0] not in {"call", "callq", "bl", "blr", "jal", "jalr", "svc", "syscall", "ecall"},
                f"{profile} unexpected leaf call or OS instruction at {index}")
        branch = BRANCH.search(op)
        if branch:
            branches.append([index, int(branch[1], 16) - base])
        offsets.append(index)
        index += len(encoding)
    require(index == len(image) and offsets == receipt["offsets"] and branches == receipt["branches"],
            f"{profile} partition and branch targets")
    caller_code = {name: decoded(objdump, artifact, name, arch) for name in CALLERS}
    for call in receipt["calls"]:
        caller = caller_code[call["caller"]]
        site = call["site"]
        raw = caller[site][0]
        require(raw.hex() == call["bytes"], f"{profile} call bytes at {site:#x}")
        call_bits = raw.hex() if arch == "x86_64" else raw[::-1].hex()
        require(direct_target(arch, site, call_bits) == base, f"{profile} call target at {site:#x}")
        for offset, encoding in call["argument_setup"]:
            require(caller[offset][0].hex() == encoding, f"{profile} caller arguments at {offset:#x}")
        require(caller[site + len(raw)][0].hex() == call["continuation"],
                f"{profile} caller continuation at {site:#x}")

    all_code = subprocess.check_output([str(objdump), "-d", str(artifact)], text=True)
    incoming = {int(site, 16) for site, _, op in INSTRUCTION.findall(all_code)
                if (match := BRANCH.search(op)) and base <= int(match[1], 16) < base + len(image)
                and not base <= int(site, 16) < base + len(image)}
    require(incoming == {call["site"] for call in receipt["calls"]},
            f"{profile} incoming branch sites")
    if arch == "riscv64":
        continuation = next(
            (raw.strip() for site, raw, _ in INSTRUCTION.findall(all_code)
             if int(site, 16) == base + len(image)), "")
        require(bool(continuation), f"{profile} final instruction fetch padding")
        padding = int(continuation, 16).to_bytes(len(continuation) // 2, "little")[:2]
        require(padding.hex() == receipt["padding"] == "0100", f"{profile} fetch padding")
    else:
        require(not receipt["padding"], f"{profile} unexpected fetch padding")
    print(f"PASS {profile} image, control flow and two callers and no callee")


def lean_image(arch):
    root = Path(__file__).resolve().parents[2] / "lean/Models"
    model = {"arm64": "ARM64", "x86_64": "X86_64", "riscv64": "RISCV64"}[arch]
    source = (root / f"QuicRxLimits{model}.lean").read_text()
    if arch == "x86_64":
        encodings = source.split("def encodings", 1)[1].split("def image", 1)[0]
        groups = re.findall(r"\(\[([0-9a-fx, ]+)\]", encodings)
        return bytes(int(value, 16) for group in groups for value in group.split(", "))
    block = source.split("def words" if arch == "arm64" else "def fetchBytes", 1)[1]
    block = block.split(":=", 1)[1].split("]", 1)[0]
    width = 4 if arch == "arm64" else 1
    return b"".join(int(value, 16).to_bytes(width, "little")
                    for value in re.findall(r"0x[0-9a-f]+", block))


def expected_links():
    source = (Path(__file__).resolve().parents[2] / "lean/Expected/QuicRxLimitsBaseline.lean").read_text()
    entries = dict(re.findall(r"^  \| \.(\w+) => (0x[0-9a-f]+)$", source, re.MULTILINE))
    calls = dict(re.findall(r"^  \| \.(\w+) => \[([0-9a-fx, ]+)\]$", source, re.MULTILINE))
    profiles = {
        "linux-arm64": "linuxArm", "windows-arm64": "windowsArm", "macos-arm64": "macosArm",
        "linux-x86_64": "linuxX86", "windows-x86_64": "windowsX86", "macos-x86_64": "macosX86",
        "linux-riscv64": "linuxRV",
    }
    require(set(entries) == set(calls) == set(profiles.values()), "unexpected Lean link registration coverage")
    return {profile: (int(entries[name], 16), [int(address, 16) for address in calls[name].split(", ")])
            for profile, name in profiles.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence_root", type=Path)
    parser.add_argument("objdump", type=Path)
    args = parser.parse_args()
    root = args.evidence_root.resolve()
    objdump = args.objdump.resolve()
    manifest = pinned_json(root / "trusted/artifacts-704ff90/runners.json", MANIFEST_SHA)
    require(manifest["source_commit"] == COMMIT, "unexpected source commit")
    require(hashlib.sha256(objdump.read_bytes()).hexdigest() == manifest["tools"]["llvm-objdump"],
            "unexpected objdump digest")
    receipt = pinned_json(root / "integration/quic-rx-limits-linked-704ff90.json", RECEIPT_SHA)
    require(set(receipt) == set(manifest["artifacts"]), "unexpected profile coverage")
    formal = expected_links()
    for profile, evidence in receipt.items():
        require(formal[profile] == (evidence["entry"], [call["site"] for call in evidence["calls"]]),
                f"{profile} Lean entry and call sites")
        check_profile(root, objdump, profile, manifest, evidence)


if __name__ == "__main__":
    main()

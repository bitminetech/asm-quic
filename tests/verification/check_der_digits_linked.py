#!/usr/bin/env python3
"""Check the pinned DER digit parser receipt against seven linked runners."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from check_linked_leaf import check_callers, direct_target, require

COMMIT = "9ef7df8a3ce2553045e5bdf8852f0d334cd928dc"
MANIFEST_SHA = "6cd6e874acbe4175736d46b6859b69c85137d4b76ab4d5a8ca2fe40bdcce7f7f"
RECEIPT_SHA = "149981c87f20d04b0e76bec323652b16a64915f5a1f77181370f0540b14f6537"
ENTRY = {
    "linux-arm64": 0x24A800,
    "linux-riscv64": 0x50690,
    "linux-x86_64": 0x23A370,
    "macos-arm64": 0x10000B130,
    "macos-x86_64": 0x10000B670,
    "windows-arm64": 0x1400143E0,
    "windows-x86_64": 0x140015B40,
}
ARGUMENTS = {
    "arm64": (
        ("e00313aa", "e00313aa", "e00313aa", "600a0091", "60120091", "601a0091", "60220091"),
        "810080d2", "410080d2", ("e13300f9", "e1830191", "e2a30191"), "e03740f9",
    ),
    "riscv64": (
        ("2685", "2685", "2685", "13852400", "13854400", "13856400", "13858400"),
        "9145", "8945", ("aef8", "8c18", "b018"), "6675",
    ),
    "x86_64": (
        ("4889df", "4889df", "4889df", "488d7b02", "488d7b04", "488d7b06", "488d7b08"),
        "48c744240804000000", "48c744240802000000", ("488d742408", "488d542410"),
        "488b442410",
    ),
}
INSTRUCTION = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f ]+)\t(.+)$", re.MULTILINE)
BRANCH = re.compile(r"0x([0-9a-f]+) <quic_der_digits(?:\+0x[0-9a-f]+)?>")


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

    entry, calls = check_callers(str(objdump), artifact, arch, {"quic_der_time": 7}, "quic_der_digits")
    base = int(entry, 16)
    require(base == ENTRY[profile] == receipt["entry"], f"{profile} entry")
    require(receipt["nested"] == [], f"{profile} receipt contains nested calls")
    require(calls["quic_der_time"] == [hex(call["site"]) for call in receipt["calls"]],
            f"{profile} caller sites")

    instructions = decoded(objdump, artifact, "quic_der_digits", arch)
    image_dir = root / "trusted/quic-der-digits-images-9ef7df8"
    image_path = image_dir / f"{profile}.bin"
    image = image_path.read_bytes()
    require(image.hex() == receipt["image"] and hashlib.sha256(image).hexdigest() == receipt["image_sha256"],
            f"{profile} image identity")
    subprocess.run(
        [sys.executable, "-B", "-E", str(Path(__file__).with_name("check_linked_leaf.py")),
         "--manifest", str(root / "trusted/artifacts-9ef7df8/runners.json"),
         "--manifest-sha256", MANIFEST_SHA, "--artifact-root", str(root), "--target", profile,
         "--image", str(image_path), "--image-sha256", receipt["image_sha256"],
         "--symbol", "quic_der_digits", "--objdump", str(objdump)],
        check=True, stdout=subprocess.PIPE, text=True,
    )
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
    if arch == "riscv64":
        padding = bytes.fromhex(receipt["padding"])
        require((image_dir / f"{profile}-fetch.bin").read_bytes() == image + padding
                and instructions[base + index][0].startswith(padding) and len(padding) == 2,
                f"{profile} final fetch granule")

    caller = decoded(objdump, artifact, "quic_der_time", arch)
    span, first_count, count, setup, continuation = ARGUMENTS[arch]
    for i, call in enumerate(receipt["calls"]):
        site = call["site"]
        require(call["caller"] == "quic_der_time", f"{profile} caller name at {site:#x}")
        raw = caller[site][0]
        require(raw.hex() == call["bytes"], f"{profile} call bytes at {site:#x}")
        call_bits = raw.hex() if arch == "x86_64" else raw[::-1].hex()
        require(direct_target(arch, site, call_bits) == base, f"{profile} call target at {site:#x}")
        for offset, encoding in call["argument_setup"]:
            require(caller[offset][0].hex() == encoding, f"{profile} caller setup at {offset:#x}")
        expected_tail = (span[i], first_count if i == 0 else count, *setup)
        tail = call["argument_setup"][-len(expected_tail):]
        address = site - sum(len(bytes.fromhex(encoding)) for encoding in expected_tail)
        for offset, encoding in zip((row[0] for row in tail), expected_tail):
            require(address == offset and caller[offset][0].hex() == encoding,
                    f"{profile} ABI argument setup at {offset:#x}")
            address += len(bytes.fromhex(encoding))
        require(caller[site + len(raw)][0].hex() == continuation == call["continuation"],
                f"{profile} call continuation at {site:#x}")
    print(f"PASS {profile} at {base:#x}: {len(image)} bytes, seven callers, zero callees, executable mapping and relocation audit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence_root", type=Path)
    parser.add_argument("objdump", type=Path)
    args = parser.parse_args()
    root = args.evidence_root.resolve()
    objdump = args.objdump.resolve()
    manifest = pinned_json(root / "trusted/artifacts-9ef7df8/runners.json", MANIFEST_SHA)
    require(manifest["source_commit"] == COMMIT, "unexpected source commit")
    require(hashlib.sha256(objdump.read_bytes()).hexdigest() == manifest["tools"]["llvm-objdump"],
            "unexpected objdump digest")
    receipt = pinned_json(root / "integration/quic-der-digits-linked-9ef7df8.json", RECEIPT_SHA)
    require(set(receipt) == set(ENTRY) == set(manifest["artifacts"]), "unexpected profile coverage")
    for profile, evidence in receipt.items():
        check_profile(root, objdump, profile, manifest, evidence)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Verify the low-s code, incoming call, and RISC-V tables in all linked profiles."""

import argparse
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import sys

from check_der_take_linked import decoded, pinned_json
from check_linked_leaf import check_callers, direct_target, require

COMMIT = "4339225db8abbf45b508bcafd3a1b9bc9ed3d1be"
MANIFEST_SHA = "d8709fc76221b86a14eb98626a589d9d2b5483434bc152640ccb063210ae28a9"
RECEIPT_SHA = "e373217e9b521d59a7725248bd52515404e96e27b03d633228613352bbea8fc1"
BRANCH = re.compile(r"0x([0-9a-f]+) <quic_low_s(?:\+0x[0-9a-f]+)?>")
CALLER = {"quic_host_verify": 1}
PROFILES = {
    "linux-arm64": "linuxArm", "windows-arm64": "windowsArm", "macos-arm64": "macosArm",
    "linux-x86_64": "linuxX86", "windows-x86_64": "windowsX86", "macos-x86_64": "macosX86",
    "linux-riscv64": "linuxRV",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def expected_coordinates():
    source = (Path(__file__).resolve().parents[2] / "lean/Expected/QuicLowSBaseline.lean").read_text()

    def values(name):
        block = source.split(f"def {name} : Profile → Address", 1)[1].split("\ndef ", 1)[0]
        return dict(re.findall(r"^  \| \.(\w+) => (\d+)$", block, re.MULTILINE))

    entries, calls = values("linkedEntry"), values("linkedCall")
    require(set(entries) == set(calls) == set(PROFILES.values()), "Lean coordinate coverage")
    return {p: (int(entries[label]), int(calls[label])) for p, label in PROFILES.items()}


def elf_readonly_bytes(data, address, size):
    require(data[:6] == b"\x7fELF\x02\x01", "expected a little-endian ELF64")
    table, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    for i in range(count):
        kind, flags, offset, va, _, file_size, _, _ = struct.unpack_from("<IIQQQQQQ", data, table + stride * i)
        if kind == 1 and va <= address and address + size <= va + file_size:
            require(flags & 4 and not flags & 2, "constant segment must be read-only")
            begin = offset + address - va
            return data[begin:begin + size]
    raise ValueError("constant lacks a loaded file-backed segment")


def riscv_table_target(instructions, site):
    auipc = int.from_bytes(instructions[site][0], "little")
    addi = int.from_bytes(instructions[site + 4][0], "little")
    require(auipc & 0xfff == 0x597, "expected auipc a1")
    require(addi & 0xfffff == 0x58593, "expected addi a1, a1")
    return site + struct.unpack("<i", struct.pack("<I", auipc & ~0xfff))[0] + (addi >> 20) - ((addi >> 31) << 12)


def check_profile(root, objdump, profile, artifact_info, receipt, expected):
    arch = profile.split("-")[1]
    artifact = root / artifact_info["path"]
    data = artifact.read_bytes()
    require(len(data) == artifact_info["size"], f"{profile} artifact extent")
    require(digest(data) == artifact_info["sha256"] == receipt["artifact_sha256"], f"{profile} artifact hash")
    entry, callers = check_callers(str(objdump), artifact, arch, CALLER, "quic_low_s")
    base = int(entry, 16)
    call, = receipt["calls"]
    site = call["site"]
    require(callers == {"quic_host_verify": [hex(site)]}, f"{profile} incoming call")
    require((base, site) == expected and base == receipt["entry"], f"{profile} Lean coordinates")
    require(not receipt["nested"] and not receipt["padding"], f"{profile} code extent")
    image_path = root / f"trusted/quic-low-s-images-4339225/{profile}.bin"
    image = image_path.read_bytes()
    require(image.hex() == receipt["image"] and digest(image) == receipt["image_sha256"], f"{profile} image")
    subprocess.run(
        [sys.executable, "-B", "-E", str(Path(__file__).with_name("check_linked_leaf.py")),
         "--manifest", str(root / "trusted/artifacts-4339225/runners.json"),
         "--manifest-sha256", MANIFEST_SHA, "--artifact-root", str(root), "--target", profile,
         "--image", str(image_path), "--image-sha256", receipt["image_sha256"],
         "--symbol", "quic_low_s", "--objdump", str(objdump)],
        check=True, stdout=subprocess.PIPE, text=True,
    )
    instructions = decoded(objdump, artifact, "quic_low_s", arch)
    offset, offsets, branches = 0, [], []
    while offset < len(image):
        encoding, op = instructions[base + offset]
        require(encoding == image[offset:offset + len(encoding)], f"{profile} instruction at {offset}")
        require(op.split()[0] not in {"call", "callq", "bl", "blr", "jal", "jalr", "svc", "syscall", "ecall"},
                f"{profile} nested call or OS instruction")
        if match := BRANCH.search(op):
            branches.append([offset, int(match[1], 16) - base])
        offsets.append(offset)
        offset += len(encoding)
    require((offset, offsets, branches) == (len(image), receipt["offsets"], receipt["branches"]),
            f"{profile} instruction partition and branches")
    caller = decoded(objdump, artifact, "quic_host_verify", arch)
    raw = caller[site][0]
    require(raw.hex() == call["bytes"], f"{profile} caller instruction")
    bits = raw.hex() if arch == "x86_64" else raw[::-1].hex()
    require(direct_target(arch, site, bits) == base, f"{profile} final call target")
    for address, instruction in call["argument_setup"]:
        require(caller[address][0].hex() == instruction, f"{profile} caller setup at {address:#x}")
    next_address = site + len(raw)
    returned, op = caller[next_address]
    require(returned.hex() == call["continuation"], f"{profile} caller status")
    if arch == "x86_64":
        require(op.startswith("testq\t%rax, %rax") and caller[next_address + len(returned)][1].startswith("jne"),
                f"{profile} rejection branch")
    else:
        require(op.startswith("cbnz" if arch == "arm64" else "bnez"), f"{profile} rejection branch")
    tables = receipt["constants"]
    if arch == "riscv64":
        require([table["offset"] for table in tables] == [7242, 7274], "RISC-V linked table offsets")
    else:
        require(not tables, f"{profile} unexpected constant region")
    for table in tables:
        target = riscv_table_target(instructions, table["site"])
        require(target == table["target"] == base + table["offset"], "RISC-V constant relocation")
        actual = elf_readonly_bytes(data, target, 32)
        require(digest(actual) == table["sha256"] and actual.hex() == table["image"], "RISC-V constant bytes")
    print(f"PASS {profile} linked image, constants, one caller, zero callees")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence_root", type=Path)
    parser.add_argument("objdump", type=Path)
    args = parser.parse_args()
    root, objdump = args.evidence_root.resolve(), args.objdump.resolve()
    manifest = pinned_json(root / "trusted/artifacts-4339225/runners.json", MANIFEST_SHA)
    require(manifest["source_commit"] == COMMIT, "unexpected source commit")
    require(digest(objdump.read_bytes()) == manifest["tools"]["llvm-objdump"], "unexpected objdump")
    receipt = pinned_json(root / "integration/quic-low-s-linked-4339225.json", RECEIPT_SHA)
    require(set(receipt) == set(manifest["artifacts"]) == set(PROFILES), "unexpected profile coverage")
    coordinates = expected_coordinates()
    for profile, evidence in receipt.items():
        check_profile(root, objdump, profile, manifest["artifacts"][profile], evidence, coordinates[profile])


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Check the pinned ALPN membership leaf receipt against seven linked runners."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

from check_linked_leaf import check_callers, direct_target, require

COMMIT = "9d0dccf806858d745a6e432c00c4039941c31887"
MANIFEST_SHA = "f0fa87ac573120662dd9d666cf07132e3b685859db2f9c4c57a68fe8cdeb2b3b"
RECEIPT_SHA = "fabdbf61ed44fd6ef0456a0f9c5bd552429e1d5a7c10b154660d2d503a6219e1"
CALLERS = {"quic_on_ee": 1, "quic_on_client_hello": 1}
INSTRUCTION = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f ]+)\t(.+)$", re.MULTILINE)
BRANCH = re.compile(r"0x([0-9a-f]+) <quic_alpn_libp2p(?:\+0x[0-9a-f]+)?>")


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

    entry, calls = check_callers(str(objdump), artifact, arch, CALLERS, "quic_alpn_libp2p")
    base = int(entry, 16)
    require(base == receipt["entry"], f"{profile} entry")
    require(receipt["nested"] == [], f"{profile} receipt contains nested calls")
    for caller in CALLERS:
        require(calls[caller] == [hex(call["site"]) for call in receipt["calls"]
                                  if call["caller"] == caller], f"{profile} {caller} sites")

    instructions = decoded(objdump, artifact, "quic_alpn_libp2p", arch)
    image_dir = root / "trusted/quic-alpn-libp2p-images-9d0dccf"
    image_path = image_dir / f"{profile}.bin"
    image = image_path.read_bytes()
    require(image.hex() == receipt["image"] and hashlib.sha256(image).hexdigest() == receipt["image_sha256"],
            f"{profile} image identity")
    subprocess.run(
        [sys.executable, "-B", "-E", str(Path(__file__).with_name("check_linked_leaf.py")),
         "--manifest", str(root / "trusted/artifacts-9d0dccf/runners.json"),
         "--manifest-sha256", MANIFEST_SHA, "--artifact-root", str(root), "--target", profile,
         "--image", str(image_path), "--image-sha256", receipt["image_sha256"],
         "--symbol", "quic_alpn_libp2p", "--objdump", str(objdump)],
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
    padding = bytes.fromhex(receipt["padding"])
    if arch == "riscv64":
        fetch = (image_dir / f"{profile}-fetch.bin").read_bytes()
        require(padding == bytes.fromhex("1300") and fetch == image + padding,
                f"{profile} four-byte maximum-width fetch")
        # This pinned runner is ELF64. Read both bytes through the load segment's
        # virtual-address-to-file mapping, apart from instruction disassembly.
        require(data[:6] == b"\x7fELF\x02\x01", f"{profile} ELF64 LE header")
        program_headers = struct.unpack_from("<Q", data, 32)[0]
        stride, count = struct.unpack_from("<HH", data, 54)
        pad_address = base + len(image)
        located = False
        for i in range(count):
            kind, flags, file_offset, address, _, file_size, _, _ = struct.unpack_from(
                "<II6Q", data, program_headers + i * stride)
            if kind == 1 and flags & 1 and address <= pad_address and pad_address + 2 <= address + file_size:
                start = file_offset + pad_address - address
                require(data[start:start + 2] == padding, f"{profile} linked padding bytes")
                located = True
        require(located, f"{profile} executable padding address")
    else:
        require(not padding, f"{profile} unexpected fetch padding")

    caller_code = {name: decoded(objdump, artifact, name, arch) for name in CALLERS}
    for call in receipt["calls"]:
        caller = caller_code[call["caller"]]
        site = call["site"]
        raw = caller[site][0]
        require(raw.hex() == call["bytes"], f"{profile} call bytes at {site:#x}")
        call_bits = raw.hex() if arch == "x86_64" else raw[::-1].hex()
        require(direct_target(arch, site, call_bits) == base, f"{profile} call target at {site:#x}")
        setup = call["argument_setup"]
        predecessors = sorted(offset for offset in caller if offset < site)[-32:]
        require(len(predecessors) == 32 and [offset for offset, _ in setup] == predecessors,
                f"{profile} 32 predecessor instructions at {site:#x}")
        for offset, encoding in setup:
            require(caller[offset][0].hex() == encoding, f"{profile} caller arguments at {offset:#x}")
        require(caller[site + len(raw)][0].hex() == call["continuation"],
                f"{profile} caller continuation at {site:#x}")

    all_code = subprocess.check_output([str(objdump), "-d", str(artifact)], text=True)
    incoming = {int(site, 16) for site, _, op in INSTRUCTION.findall(all_code)
                if (match := BRANCH.search(op)) and base <= int(match[1], 16) < base + len(image)
                and not base <= int(site, 16) < base + len(image)}
    require(not receipt.get("inline_label_bytes"), f"{profile} unexpected inline labels")
    require(incoming == {call["site"] for call in receipt["calls"]},
            f"{profile} incoming branch sites")
    print(f"PASS {profile} image, control flow and two immediate callers")


def expected_links():
    source = (Path(__file__).resolve().parents[2] / "lean/Expected/QuicAlpnLibp2pBaseline.lean").read_text()
    entries_source, calls_source = source.split("def linkedCall", 1)
    calls_source = calls_source.split("def imageExtent", 1)[0]
    rows = r"^  \| \.(\w+) => (0x[0-9a-f]+)$"
    entries = dict(re.findall(rows, entries_source, re.MULTILINE))
    call_rows = r"^  \| \.(\w+), \.(\w+) => (0x[0-9a-f]+)$"
    calls = {}
    for profile, role, address in re.findall(call_rows, calls_source, re.MULTILINE):
        calls.setdefault(profile, {})[role] = int(address, 16)
    profiles = {
        "linux-arm64": "linuxArm", "windows-arm64": "windowsArm", "macos-arm64": "macosArm",
        "linux-x86_64": "linuxX86", "windows-x86_64": "windowsX86", "macos-x86_64": "macosX86",
        "linux-riscv64": "linuxRV",
    }
    require(set(entries) == set(calls) == set(profiles.values()), "unexpected Lean link registration coverage")
    return {profile: (int(entries[name], 16), [calls[name]["encryptedExtensions"], calls[name]["clientHello"]])
            for profile, name in profiles.items()}


def formal_images():
    models = Path(__file__).resolve().parents[2] / "lean/Models"
    stem = "QuicAlpnLibp2p"
    def source(isa, start, end):
        text = (models / f"{stem}{isa}.lean").read_text()
        return text.split(start, 1)[1].split(end, 1)[0]
    arm = source("ARM64", "def words", "def image")
    x86 = source("X86_64", "def encodings", "def image")
    rv = source("RISCV64", "def bytes", "def offsets")
    return {
        "arm64": b"".join(int(word, 16).to_bytes(4, "little") for word in re.findall(r"0x[0-9a-f]{8}", arm)),
        "x86_64": b"".join(bytes.fromhex(group.replace("0x", "").replace(",", ""))
                           for group in re.findall(r"\(\[([^]]+)\],", x86)),
        "riscv64": bytes(int(byte, 16) for byte in re.findall(r"0x[0-9a-f]{2}", rv)),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence_root", type=Path)
    parser.add_argument("objdump", type=Path)
    args = parser.parse_args()
    root = args.evidence_root.resolve()
    objdump = args.objdump.resolve()
    manifest = pinned_json(root / "trusted/artifacts-9d0dccf/runners.json", MANIFEST_SHA)
    require(manifest["source_commit"] == COMMIT, "unexpected source commit")
    require(hashlib.sha256(objdump.read_bytes()).hexdigest() == manifest["tools"]["llvm-objdump"],
            "unexpected objdump digest")
    receipt = pinned_json(root / "integration/quic-alpn-libp2p-staging-linked-9d0dccf.json", RECEIPT_SHA)
    require(set(receipt) == set(manifest["artifacts"]), "unexpected profile coverage")
    formal = expected_links()
    images = formal_images()
    for profile, evidence in receipt.items():
        require(formal[profile] == (evidence["entry"], [next(call["site"] for call in evidence["calls"] if call["caller"] == caller) for caller in CALLERS]),
                f"{profile} Lean entry and call sites")
        require(images[profile.split("-", 1)[1]].hex() == evidence["image"] + evidence["padding"],
                f"{profile} model image")
        check_profile(root, objdump, profile, manifest, evidence)


if __name__ == "__main__":
    main()

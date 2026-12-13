"""Check the registered CID store and audited caller bytes in the seven linked runners."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from check_linked_leaf import macho, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges

PROFILES = {
    "linux-arm64": "linuxArm",
    "linux-riscv64": "linuxRV",
    "linux-x86_64": "linuxX86",
    "macos-arm64": "macosArm",
    "macos-x86_64": "macosX86",
    "windows-arm64": "windowsArm",
    "windows-x86_64": "windowsX86",
}
CALLERS = {
    "quic_on_datagram": 2,
    "quic_accept": 3,
    "quic_on_retry": 2,
    "quic_frame_new_cid": 1,
}


def read_pinned(path, digest):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == digest, f"digest mismatch for {path}")
    return data


def bytes_hex(lean_bytes):
    return "".join(re.findall(r"0x([0-9a-f]{2})", lean_bytes))


def check(base, sealed):
    manifest = json.loads(read_pinned(
        base / "trusted/artifacts-6daaf54/runners.json",
        "8eb4b73f71e22530e98cb5ad2c0d5cb9dbafaee82fffa0334cbaed9f02e009aa",
    ))
    audited = json.loads(read_pinned(
        base / "integration/quic-cid-put-staging-linked-6daaf54.json",
        "1655ef2c0f0f11bf8ff67fe3ff30742759df6edfded9e379d1436126b7fd6465",
    ))
    expected = read_pinned(
        sealed, "43d563da9b57117d205122217f99caf2a9550427ce9394e0f024729ca3d6d709",
    ).decode()
    objdump = base / "tools/llvm/bin/llvm-objdump"
    read_pinned(objdump, manifest["tools"]["llvm-objdump"])

    for target, profile in PROFILES.items():
        row = audited[target]
        artifact = manifest["artifacts"][target]
        path = base / artifact["path"]
        data = read_pinned(path, row["artifact_sha256"])
        require(row["artifact_sha256"] == artifact["sha256"], f"manifest disagrees for {target}")

        receipt = re.search(rf"\| \.{profile} =>\s*⟨(\d+),\s*\[(.*?)\],\s*\[(.*?)\],(.*?)]⟩\n",
                            expected, re.DOTALL)
        require(receipt is not None, f"missing registered receipt for {target}")
        os_name, isa = target.split("-")
        suffix = row["padding"] if isa == "riscv64" else ""
        require((int(receipt[1]), bytes_hex(receipt[2]), bytes_hex(receipt[3])) ==
                (row["entry"], row["image"], suffix), f"helper image mismatch for {target}")

        calls = row["calls"]
        require(Counter(call["caller"] for call in calls) == CALLERS, f"unexpected callers for {target}")
        registered = [(int(pc), bytes_hex(call), bytes_hex(resume)) for pc, call, resume in
                      re.findall(r"⟨(\d+), \[(.*?)\], \[(.*?)\]⟩", receipt[4])]
        require(registered == [(c["site"], c["bytes"], c["continuation"]) for c in calls],
                f"registered call roster differs from audit for {target}")

        image = bytes.fromhex(row["image"] + suffix)
        spans = [(row["entry"], image)]
        for call in calls:
            prior = call["argument_setup"]
            require(len(prior) == 32, f"expected 32 predecessor instructions for {target}")
            position = prior[0][0]
            for pc, raw in prior:
                encoding = bytes.fromhex(raw)
                require(pc == position, f"non-contiguous caller instructions for {target}")
                spans.append((pc, encoding))
                position += len(encoding)
            require(position == call["site"], f"predecessors miss call for {target}")
            encoding = bytes.fromhex(call["bytes"])
            spans.append((position, encoding))
            spans.append((position + len(encoding), bytes.fromhex(call["continuation"])))

        page = 4096
        if os_name == "linux":
            regions, relocations = elf_ranges(data, isa)
        elif os_name == "windows":
            regions, relocations = pe_ranges(data)
        else:
            cpu = {"x86_64": 0x01000007, "arm64": 0x0100000C}[isa]
            info = macho(path, image, "quic_cid_put", cpu, objdump)
            require(int(info["address"], 16) == row["entry"], f"Mach-O symbol differs for {target}")
            regions, relocations = macho_ranges(data, objdump, path)
            if isa == "arm64":
                page = 16384
        check_ranges(data, regions, relocations, spans, page)
        print(f"PASS {target} mapped helper, eight calls, predecessors and continuations", flush=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))

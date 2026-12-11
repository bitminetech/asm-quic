"""Connect the independently compiled range-removal registrations to the linked report."""

import argparse
import ast
import hashlib
import json
from pathlib import Path

PROFILES = {
    "linux-arm64": ("ARM64", "ARM64"),
    "windows-arm64": ("ARM64", "ARM64"),
    "macos-arm64": ("ARM64", "ARM64"),
    "linux-x86_64": ("X86", "X86_64"),
    "windows-x86_64": ("X86", "X86_64"),
    "macos-x86_64": ("X86", "X86_64"),
    "linux-riscv64": ("RISCV64", "RISCV64"),
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("registrations", type=Path)
    args = parser.parse_args()

    # Format helpers emit progress lines before the linked JSON report.
    _, report = args.report.read_text().split("\n{", maxsplit=1)
    linked = json.loads("{" + report)
    manifest = json.loads(args.manifest.read_text())
    require(linked.keys() == manifest["artifacts"].keys() == PROFILES.keys(), "unexpected profile roster")
    for target, (suffix, namespace) in sorted(PROFILES.items()):
        os_name, isa = target.split("-")
        image = (args.registrations / f"{target}.image").read_bytes()
        entry, (displacement, call_bytes, continuation_bytes), retired = ast.literal_eval(
            (args.registrations / f"{target}.registration").read_text()
        )
        placement = linked[target]
        require(hashlib.sha256(image).hexdigest() == placement["image_sha256"], f"image differs for {target}")
        require(entry == int(placement["entry"], 16), f"entry differs for {target}")
        require(retired == placement["retire_sites"], f"retirement sites differ for {target}")
        width = 5 if isa == "x86_64" else 4
        require(len(placement["calls"]) == 1, f"incoming call count differs for {target}")
        caller = placement["calls"][0]
        require(caller["caller"] == "quic_recv_pn", f"incoming caller differs for {target}")
        require(displacement == entry - int(caller["site"], 16), f"displacement differs for {target}")
        require(bytes(call_bytes).hex() == caller["bytes"], f"incoming call bytes differ for {target}")
        require(int(caller["continuation"], 16) == int(caller["site"], 16) + width,
                f"continuation address differs for {target}")
        require(bytes(continuation_bytes).hex() == caller["continuation_bytes"],
                f"continuation bytes differ for {target}")
        record = {
            "function": "quic_range_remove",
            "proof": "equal",
            "validated": "development-baseline",
            "target": target,
            "boundary": placement["format"] + "/core",
            "source_commit": manifest["source_commit"],
            "artifact_sha256": manifest["artifacts"][target]["sha256"],
            "linked_entry": placement["entry"],
            "image_sha256": placement["image_sha256"],
            "provider": f"Proofs.QuicRangeRemove{suffix}Baseline",
            "expected": f"Quic.RangeRemove.{namespace}.{os_name.capitalize()}Expected",
            "theorem": f"Quic.RangeRemove.{namespace}.{os_name}_equal",
            "runtime_premises": "docs/formal/quic-range-remove.md#entry-and-runtime-premises",
        }
        print(json.dumps(record, sort_keys=True))


if __name__ == "__main__":
    main()

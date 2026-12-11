"""Bind independently compiled zero baselines to the sealed linked report."""

import argparse
import ast
import json
from pathlib import Path

from check_zero_linked import IMAGE_DIGEST, MANIFEST, OFFSETS, SOURCE
from check_linked_leaf import require
from check_ring_tidy_linked import digest


REPORT = "86f1fd02e33b2283755f42036d11eafa52fe9978e8feed9e2c2f33cdaebe8c02"
TARGETS = {
    "x86_64": ("X86Baseline", "X86_64", 5),
    "arm64": ("ARM64Baseline", "ARM64", 4),
    "riscv64": ("RISCV64Baseline", "RISCV64", 4),
}
FORMATS = {"linux": "ELF", "macos": "Mach-O", "windows": "PE"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("linked_report", type=Path)
    parser.add_argument("registrations", type=Path)
    args = parser.parse_args()

    require(digest(args.manifest) == MANIFEST, "runner manifest differs")
    require(digest(args.linked_report) == REPORT, "independent linked report differs")
    manifest = json.loads(args.manifest.read_text())
    linked = json.loads(args.linked_report.read_text())
    require(manifest["source_commit"] == SOURCE, "source revision differs")
    profiles = {f"{os_name}-{isa}" for os_name in FORMATS for isa in ("x86_64", "arm64")}
    profiles.add("linux-riscv64")
    require(set(linked) == set(manifest["artifacts"]) == profiles, "profile roster differs")

    for profile in sorted(profiles):
        os_name, isa = profile.split("-")
        suffix, namespace, width = TARGETS[isa]
        runner = manifest["artifacts"][profile]
        path = args.workspace / runner["path"]
        require(path.stat().st_size == runner["size"] and digest(path) == runner["sha256"],
                f"{profile} runner differs")
        image = args.registrations / f"{profile}.image"
        entry, count, sites, padding = ast.literal_eval(
            (args.registrations / f"{profile}.registration").read_text())
        placement = linked[profile]
        calls = placement["calls"]
        require(digest(image) == IMAGE_DIGEST[isa], f"{profile} symbolic image differs")
        require(entry == int(placement["entry"], 16), f"{profile} linked entry differs")
        require(bytes(padding).hex() == placement["fetch_padding"], f"{profile} fetch pad differs")
        require(sites == OFFSETS[isa], f"{profile} instruction sites differ")
        require(count == len(calls), f"{profile} linked call count differs")
        require(len({call["offset"] for call in calls}) == count, f"{profile} duplicate call PC")
        for call in calls:
            require(len(bytes.fromhex(call["bytes"])) == width, f"{profile} call width differs")
            require(bytes.fromhex(call["continuation_bytes"]), f"{profile} empty continuation")

        prefix = f"Quic.Zero.{namespace}"
        print(json.dumps({
            "artifact_sha256": runner["sha256"],
            "boundary": f"{FORMATS[os_name]}/core",
            "calls": count,
            "expected": f"{prefix}.{os_name.capitalize()}Expected",
            "function": "quic_zero",
            "image_sha256": IMAGE_DIGEST[isa],
            "linked_entry": placement["entry"],
            "linked_report_sha256": REPORT,
            "proof": "equal",
            "provider": f"Proofs.QuicZero{suffix}",
            "runtime_premises": "docs/formal/quic-zero.md#entry-and-runtime-premises",
            "source_commit": SOURCE,
            "target": profile,
            "theorem": f"{prefix}.{os_name}_equal",
            "validated": "development-baseline",
        }, sort_keys=True))


if __name__ == "__main__":
    main()

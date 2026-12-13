#!/usr/bin/env python3
"""Bind the replayed CRYPTO receive compaction images and call sites to the sealed runners."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

from check_linked_leaf import check_callers, direct_target, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main(evidence, replay):
    trusted = evidence / "trusted"
    manifest = json.loads((trusted / "artifacts-16382f3/runners.json").read_text())
    audited = json.loads((evidence / "integration/quic-crx-compact-linked-16382f3.json").read_text())
    objdump = evidence / "tools/llvm/bin/llvm-objdump"
    require(digest(objdump.read_bytes()) == manifest["tools"]["llvm-objdump"], "objdump identity differs")
    require(manifest["source_commit"] == "16382f3fdb45e09e252718fca6c0ca41e7324bf0",
            "unexpected runner source revision")
    profiles = {}
    for line in (replay / "sites.txt").read_text().splitlines():
        name, entry, site = line.split()
        require(name not in profiles, "duplicate Lean profile")
        profiles[name] = int(entry), int(site)
    require(set(profiles) == set(audited) == set(manifest["artifacts"]) and len(profiles) == 7,
            "unexpected target roster")
    callers = {"quic_tls_feed": 1}
    for profile, (entry, site) in profiles.items():
        os_name, isa = profile.split("-")
        record = manifest["artifacts"][profile]
        audit = audited[profile]
        artifact = evidence / record["path"]
        data = artifact.read_bytes()
        require(len(data) == record["size"] and digest(data) == record["sha256"] == audit["artifact_sha256"],
                f"{profile} runner identity differs")
        raw = (replay / f"{profile}.bin").read_bytes()
        sealed = (trusted / f"quic-crx-compact-images-16382f3/{profile}.bin").read_bytes()
        require(raw == sealed == bytes.fromhex(audit["image"]) and digest(raw) == audit["image_sha256"],
                f"{profile} linked instruction bytes differ")
        require(entry == audit["entry"] and [site] == [c["site"] for c in audit["calls"]],
                f"{profile} Lean entry or direct-call sites differ")
        require(Counter(c["caller"] for c in audit["calls"]) == callers and not audit["nested"],
                f"{profile} caller or callee roster differs")
        seen_entry, seen_calls = check_callers(objdump, artifact, isa, callers, "quic_crx_compact")
        require(int(seen_entry, 16) == entry and
                sorted(int(site, 16) for calls in seen_calls.values() for site in calls) == [site],
                f"{profile} linked caller sites differ")
        call_bytes = (replay / f"{profile}.call").read_bytes()
        continuation = (replay / f"{profile}.resume").read_bytes()
        protected = [(entry, raw)]
        for call in audit["calls"]:
            site = call["site"]
            code = bytes.fromhex(call["bytes"])
            require(code == call_bytes and bytes.fromhex(call["continuation"]) == continuation,
                    f"{profile} Lean caller bytes differ")
            operand = code.hex() if isa == "x86_64" else code[::-1].hex()
            require(direct_target(isa, site, operand) == entry, f"{profile} linked call target differs")
            protected.append((site, code))
            protected.append((site + len(code), bytes.fromhex(call["continuation"])))
            protected.extend((setup_site, bytes.fromhex(setup)) for setup_site, setup in call["argument_setup"])
        if os_name == "linux":
            regions, relocations = elf_ranges(data, isa)
        elif os_name == "macos":
            regions, relocations = macho_ranges(data, objdump, artifact)
        else:
            regions, relocations = pe_ranges(data)
        check_ranges(data, regions, relocations, protected, 16384 if profile == "macos-arm64" else 4096)
        print(f"PASS linked bytes and one direct call {profile}")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))

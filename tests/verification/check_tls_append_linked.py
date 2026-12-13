#!/usr/bin/env python3
"""Bind the replayed TLS append images and call sites to the sealed runners."""

from collections import Counter
import hashlib
import json
import re
import subprocess
from pathlib import Path
import sys

from check_linked_leaf import check_callers, direct_target, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges


def digest(data):
    return hashlib.sha256(data).hexdigest()


def tail_target(isa, site, code):
    if isa == "x86_64":
        require(code[:1] == bytes([0xE9]), "expected x86-64 near jump")
        return direct_target(isa, site, (bytes([0xE8]) + code[1:]).hex())
    word = int.from_bytes(code, "little")
    require(len(code) == 4, "expected 32-bit tail instruction")
    if isa == "arm64":
        require(word >> 26 == 0x5, "expected ARM64 B")
        word |= 1 << 31
    else:
        require(word & 0xfff == 0x6f, "expected RV64 JAL to zero")
        word |= 1 << 7
    return direct_target(isa, site, f"{word:08x}")


def main(evidence, replay):
    trusted = evidence / "trusted"
    manifest = json.loads((trusted / "artifacts-990577e/runners.json").read_text())
    audited = json.loads((evidence / "integration/quic-tls-append-linked-990577e.json").read_text())
    objdump = evidence / "tools/llvm/bin/llvm-objdump"
    require(digest(objdump.read_bytes()) == manifest["tools"]["llvm-objdump"], "objdump identity differs")
    require(manifest["source_commit"] == "990577e03d11a868abdfbbe385223a014e98e429",
            "unexpected runner source revision")
    profiles = {}
    for line in (replay / "sites.txt").read_text().splitlines():
        name, entry, *calls = line.split()
        require(name not in profiles, "duplicate Lean profile")
        profiles[name] = int(entry), sorted(map(int, calls))
    require(set(profiles) == set(audited) == set(manifest["artifacts"]) and len(profiles) == 7,
            "unexpected target roster")
    direct = {"quic_crypto_out": 1}
    inbound = {"quic_tls_message": 6}
    for profile, (entry, sites) in profiles.items():
        os_name, isa = profile.split("-")
        record = manifest["artifacts"][profile]
        audit = audited[profile]
        artifact = evidence / record["path"]
        data = artifact.read_bytes()
        require(len(data) == record["size"] and digest(data) == record["sha256"] == audit["artifact_sha256"],
                f"{profile} runner identity differs")
        raw = (replay / f"{isa}.bin").read_bytes()
        sealed = (trusted / f"quic-tls-append-images-990577e/{profile}.bin").read_bytes()
        require(raw == sealed == bytes.fromhex(audit["image"]) and digest(raw) == audit["image_sha256"],
                f"{profile} linked instruction bytes differ")
        require(entry == audit["entry"] and sites == sorted(c["site"] for c in audit["calls"]),
                f"{profile} Lean entry or direct-call sites differ")
        require(Counter(c["caller"] for c in audit["calls"]) == direct | inbound and not audit["nested"],
                f"{profile} caller or callee roster differs")
        seen_entry, seen_direct = check_callers(objdump, artifact, isa, direct, "quic_tls_append")
        wrapper, seen_inbound = check_callers(objdump, artifact, isa, inbound, "quic_append_in")
        wrapper = int(wrapper, 16)
        linked_calls = [int(site, 16) for calls in (seen_direct | seen_inbound).values() for site in calls]
        require(int(seen_entry, 16) == entry and sorted(linked_calls) == sites,
                f"{profile} linked caller sites differ")
        protected = [(entry, raw)]
        for call in audit["calls"]:
            site = call["site"]
            code = bytes.fromhex(call["bytes"])
            operand = code.hex() if isa == "x86_64" else code[::-1].hex()
            via = call["caller"] == "quic_tls_message"
            target = wrapper if via else entry
            require(call["via_wrapper"] == via and call["target"] == target and
                    direct_target(isa, site, operand) == target, f"{profile} linked call target differs")
            protected.append((site, code))
            protected.append((site + len(code), bytes.fromhex(call["continuation"])))
            protected.extend((setup_site, bytes.fromhex(setup)) for setup_site, setup in call["argument_setup"])
        require(len(audit["transfers"]) == 1, f"{profile} expected one tail transfer")
        transfer, = audit["transfers"]
        code = bytes.fromhex(transfer["bytes"])
        require(transfer["tail"] and transfer["caller"] == "quic_append_in" and
                transfer["site"] == wrapper and transfer["target"] == entry and
                tail_target(isa, wrapper, code) == entry, f"{profile} tail target differs")
        disassembly = subprocess.check_output(
            [str(objdump), "-d", "--disassemble-symbols=quic_append_in", str(artifact)], text=True)
        tail_sites = re.findall(r"^\s*([0-9a-f]+):\s+[0-9a-f ]+\t(?:jmp|b|j)\s+"
                                r"0x([0-9a-f]+) <quic_tls_append>$", disassembly, re.MULTILINE)
        require([(int(a, 16), int(b, 16)) for a, b in tail_sites] == [(wrapper, entry)],
                f"{profile} wrapper disassembly differs")
        protected.append((wrapper, code))
        if os_name == "linux":
            regions, relocations = elf_ranges(data, isa)
        elif os_name == "macos":
            regions, relocations = macho_ranges(data, objdump, artifact)
        else:
            regions, relocations = pe_ranges(data)
        check_ranges(data, regions, relocations, protected, 16384 if profile == "macos-arm64" else 4096)
        print(f"PASS linked bytes and direct call, six incoming calls and tail transfer {profile}")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))

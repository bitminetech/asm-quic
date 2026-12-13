#!/usr/bin/env python3
"""Bind both DER reader bodies and their call sites to the pinned runners."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from check_der_int_get_linked import call_target, sealed


def image_check(root, profile, artifact_manifest, digest, symbol, image, sha, callers):
    objdump = root / "tools/llvm/bin/llvm-objdump"
    checker = Path(__file__).with_name("check_linked_leaf.py")
    args = [
        sys.executable, str(checker), "--manifest", str(artifact_manifest),
        "--manifest-sha256", digest, "--artifact-root", str(root),
        "--target", profile, "--symbol", symbol, "--image", str(image),
        "--image-sha256", sha, "--objdump", str(objdump),
    ]
    for name, count in callers.items():
        args.extend(("--call-count", name, str(count)))
    return json.loads(subprocess.check_output(args, text=True).splitlines()[-1])


def check(root, registration):
    manifest_path = root / "trusted/artifacts-f5d6609/runners.json"
    manifest_hash = "1b1fe14cb335062b9c0c7d43ce3e235c9db3c653028410c82489304f5849d2a8"
    wrapper = json.loads(sealed(
        root / "integration/quic-der-sig-get-linked-f5d6609.json",
        "b8a1cbcbd203fa2f366aeb1883b66635dfa11ebcd8751d0caf2d130b510519b4",
    ))
    integer = json.loads(sealed(
        root / "integration/quic-der-int-get-linked-f5d6609.json",
        "400d1338bc123f089a9dfed85551c50298ab6dbf414ed3b9a3c3c301236de5de",
    ))
    runtime = sealed(
        root / "integration/focused-images-f5d6609/quic_der_sig_get.log",
        "bd5fc47c387b409fa8a86832292918e83a978ab145972af2eec11de671751450",
    ).decode().splitlines()
    profiles = set()
    callers = {name: 1 for name in ("quic_cert_selfsig", "quic_host_verify", "quic_on_cv")}
    for line in registration.read_text().splitlines():
        profile, *fields = line.split()
        entry, callee, caller1, caller2, caller3, r, s = map(int, fields)
        if profile in profiles:
            raise ValueError(f"{profile} has duplicate registration")
        profiles.add(profile)
        modeled_wrapper = (registration.parent / f"{profile}.bin").read_bytes()
        row = wrapper[profile]
        leaf = integer[profile]
        if modeled_wrapper != bytes.fromhex(row["image"]):
            raise ValueError(f"{profile} Lean wrapper image disagrees with the linked audit")
        if (row["entry"], leaf["entry"]) != (entry, callee) or leaf["nested"]:
            raise ValueError(f"{profile} wrapper or leaf symbol differs from the audit")
        if [call["site"] for call in row["calls"]] != [caller1, caller2, caller3]:
            raise ValueError(f"{profile} caller registration differs from the audit")
        if [call["site"] for call in row["nested"]] != [r, s]:
            raise ValueError(f"{profile} nested registration differs from the audit")
        for call in row["nested"]:
            code = bytes.fromhex(call["bytes"])
            at = call["site"] - entry
            wrapper_bytes = bytes.fromhex(row["image"])
            if call["callee"] != "quic_der_int_get" or wrapper_bytes[at:at + len(code)] != code:
                raise ValueError(f"{profile} outgoing call disagrees with modeled bytes")
            if call_target(profile, call["site"], code) != callee:
                raise ValueError(f"{profile} outgoing call has a different target")
        for unit, audit, expected_entry, sites, call_counts in (
            ("sig", row, entry, [caller1, caller2, caller3], callers),
            ("int", leaf, callee, [r, s], {"quic_der_sig_get": 2}),
        ):
            image = root / f"trusted/quic-der-{unit}-get-images-f5d6609/{profile}.bin"
            if image.read_bytes() != bytes.fromhex(audit["image"]):
                raise ValueError(f"{profile} {unit} image disagrees with its audit")
            checked = image_check(root, profile, manifest_path, manifest_hash,
                                  f"quic_der_{unit}_get", image, audit["image_sha256"], call_counts)
            actual_sites = [int(site, 16) for group in checked["call_sites"].values() for site in group]
            if int(checked["entry"], 16) != expected_entry or sorted(actual_sites) != sorted(sites):
                raise ValueError(f"{profile} {unit} linked call edges disagree")
        if f"PASS {profile} exact function bytes and 241664 cases" not in runtime:
            raise ValueError(f"{profile} exact bodies lack runtime evidence")
        print(f"PASS {profile} linked wrapper, checked callee, five direct calls and focused runtime evidence")
    if profiles != wrapper.keys() or profiles != integer.keys():
        raise ValueError("incomplete profile registration")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence_root", type=Path)
    parser.add_argument("registration", type=Path)
    args = parser.parse_args()
    check(args.evidence_root.resolve(), args.registration.resolve())

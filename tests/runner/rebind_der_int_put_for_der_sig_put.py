"""Replace only the linked coordinates in an isolated DER INTEGER replay."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import tarfile


AUDIT_SHA256 = "3d67017533e0f33f15961209c9b3b4da67d9bd17aeba9fae2767782b87dd989f"
CALLEE_SHA256 = "794ce38091428927f1f09a2a7eecf4cbce267683d8fe13180cc2bf1470225f8b"
PROFILES = {
    "linuxX86": "linux-x86_64",
    "windowsX86": "windows-x86_64",
    "macosX86": "macos-x86_64",
    "linuxArm": "linux-arm64",
    "windowsArm": "windows-arm64",
    "macosArm": "macos-arm64",
    "linuxRV": "linux-riscv64",
}


def checked_bytes(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise SystemExit(f"Unexpected digest for {path}")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audit", type=Path)
    parser.add_argument("callee_expected_tar", type=Path)
    parser.add_argument("isolated_output", type=Path)
    args = parser.parse_args()
    audit = json.loads(checked_bytes(args.audit, AUDIT_SHA256))
    archive = checked_bytes(args.callee_expected_tar, CALLEE_SHA256)
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        source = tar.extractfile("lean/Expected/QuicDerIntPutBaseline.lean").read().decode()

    entries = ["def linkedEntry : Profile → Address"]
    calls = ["def linkedCalls : Profile → List Address"]
    for profile, audit_name in PROFILES.items():
        nested = audit[audit_name]["nested"]
        if len(nested) != 2 or any(row["callee"] != "quic_der_int_put" for row in nested):
            raise SystemExit(f"Expected two DER INTEGER calls for {audit_name}")
        if nested[0]["target"] != nested[1]["target"]:
            raise SystemExit(f"Nested targets disagree for {audit_name}")
        entries.append(f"  | .{profile} => {nested[0]['target']:#x}")
        locations = ", ".join(f"{row['site']:#x}" for row in nested)
        calls.append(f"  | .{profile} => [{locations}]")
    replacement = "\n\n".join(("\n".join(entries), "\n".join(calls))) + "\n\n"
    updated, count = re.subn(
        r"def linkedEntry : Profile → Address\n.*?(?=def imageExtent)", replacement, source, flags=re.S
    )
    if count != 1:
        raise SystemExit("Unexpected layout in the frozen callee contract")
    with args.isolated_output.open("x", encoding="utf-8") as output:
        output.write(updated)


if __name__ == "__main__":
    main()

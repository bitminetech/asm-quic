"""Verify the complete vendored EthLib source set against its pinned hashes."""

import hashlib
import json
from pathlib import Path
import re


def main():
    imports = Path(__file__).resolve().parents[2] / "lean" / "Imports"
    lock = json.loads((imports / "ethlib.lock.json").read_text(encoding="utf-8"))
    root = imports / "ethlib"
    expected = dict(lock["sha256"])
    for name, extraction in lock.get("extractions", {}).items():
        if name in expected:
            raise SystemExit(f"Duplicate EthLib source lock entry: {name}")
        if not re.fullmatch(r"[0-9a-f]{64}", extraction["original_sha256"]) or not extraction["names"]:
            raise SystemExit(f"Invalid EthLib extraction metadata: {name}")
        expected[name] = extraction["sha256"]
    if not re.fullmatch(r"[0-9a-f]{40}", lock["commit"]):
        raise SystemExit("Invalid EthLib revision")
    entries = list(root.rglob("*"))
    if root.is_symlink() or any(path.is_symlink() for path in entries):
        raise SystemExit("Symlink in vendored EthLib source")
    actual = {path.relative_to(root).as_posix(): path for path in entries if path.is_file()}
    if set(actual) != set(expected):
        raise SystemExit("EthLib source set differs from the lock")
    for name, path in actual.items():
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected[name]:
            raise SystemExit(f"EthLib checksum mismatch: {name}")
    print(f"PASS EthLib ({len(expected)} pinned files)")


if __name__ == "__main__":
    main()

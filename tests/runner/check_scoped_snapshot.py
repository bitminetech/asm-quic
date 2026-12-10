"""Replay the ARM64 scoped put16 theorem against an externally pinned closure.

This is NOT an equal-claim checker. Run a reviewed copy inside an externally
managed sandbox with no network, a read-only trusted tree, checker and Lean
installation, and a private writable temporary directory. Candidate Lean code
can execute metaprograms; this script does not itself establish isolation.
The caller supplies the SHA-256 of its trusted JSON configuration independently
of the candidate checkout. The JSON pins the entire trusted olean tree and this
checker. The Lean toolchain and operating-system image must also be pinned by
the external runner.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


THEOREM = "Quic.Put16.ARM64.scoped_expected"
EXPECTED = "Quic.Put16.ARM64.ScopedExpected"
PROOF_MODULE = "CandidateProof"
EXPECTED_MODULE = "Requirements.QuicPut16ARM64"


def digest_file(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def digest_tree(root):
    """Hash every regular file and relative name, rejecting links and specials."""
    root = root.resolve(strict=True)
    entries = sorted(root.rglob("*"), key=lambda p: p.relative_to(root).as_posix())
    h = hashlib.sha256(b"asm-quic-scoped-olean-tree-v1\0")
    for path in entries:
        if path.is_symlink():
            raise ValueError(f"symbolic links are forbidden in the trusted tree: {path}")
        if path.is_dir():
            continue
        if not path.is_file():
            raise ValueError(f"non-regular file in trusted tree: {path}")
        name = path.relative_to(root).as_posix().encode("utf-8")
        h.update(len(name).to_bytes(8, "big"))
        h.update(name)
        h.update(bytes.fromhex(digest_file(path)))
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--config-sha256", required=True)
    parser.add_argument("--trusted-oleans", type=Path, required=True)
    parser.add_argument("--lean-bin", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, required=True)
    args = parser.parse_args()
    if digest_file(args.config) != args.config_sha256:
        raise ValueError("external configuration digest mismatch")
    config = json.loads(args.config.read_text())
    if set(config) != {"trusted_oleans_sha256", "checker_sha256"}:
        raise ValueError("unexpected external configuration keys")
    trusted = args.trusted_oleans.resolve(strict=True)
    checker = Path(__file__).resolve().parent / "lean" / "CheckScoped.lean"
    if digest_file(checker) != config["checker_sha256"]:
        raise ValueError("checker does not match the external configuration")
    if digest_tree(trusted) != config["trusted_oleans_sha256"]:
        raise ValueError("trusted olean closure does not match the external configuration")
    if (trusted / "CandidateProof.olean").exists():
        raise ValueError("trusted tree must not contain the candidate proof module")
    lean = args.lean_bin.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="quic-put16-scoped-") as temp:
        work = Path(temp)
        source = work / "CandidateProof.lean"
        source.write_bytes(args.candidate.read_bytes())
        env = {"PATH": str(lean.parent) + ":/usr/bin:/bin", "HOME": temp,
               "LEAN_PATH": str(trusted) + os.pathsep + temp}
        subprocess.run([str(lean), "-j", "1", "-t", "0", "-o",
                        str(work / "CandidateProof.olean"), str(source)],
                       cwd=temp, env=env, check=True)
        subprocess.run([str(lean), "-j", "1", "-t", "0", "--run", str(checker),
                        PROOF_MODULE, EXPECTED_MODULE, THEOREM, EXPECTED],
                       cwd=temp, env=env, check=True)
    print("PASS scoped replay; artifact binding and full baseline remain separate")


if __name__ == "__main__":
    main()

"""Check a Linux ARM64 put16 proof and linked image against external pins.

The reviewed checker, expected olean closure, toolchain and external config
must be supplied independently of the candidate. Run inside a disposable,
network-isolated container with those inputs and artifact read-only and a
private writable workspace; this script does not provide that isolation. The
container/Lean installation and runtime loader correspondence must also be
pinned by the trusted caller. A pass does not establish caller proofs or mark
the function as verified automatically.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check_scoped_snapshot import digest_file, digest_tree


CANDIDATES = [
    ("QuicPut16ARM64", "CandidateCore", {}),
    ("QuicPut16ARM64Trace", "CandidateTrace", {"Proofs.QuicPut16ARM64": "CandidateCore"}),
    ("QuicPut16ARM64Contract", "CandidateContract", {"Proofs.QuicPut16ARM64Trace": "CandidateTrace"}),
    ("QuicPut16ARM64Equal", "CandidateEqual", {"Proofs.QuicPut16ARM64Contract": "CandidateContract"}),
]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--config", required=True, type=Path)
    p.add_argument("--config-sha256", required=True)
    p.add_argument("--trusted-oleans", required=True, type=Path)
    p.add_argument("--lean-bin", required=True, type=Path)
    p.add_argument("--candidate-dir", required=True, type=Path)
    p.add_argument("--image", required=True, type=Path)
    p.add_argument("--artifact", required=True, type=Path)
    a = p.parse_args()
    if digest_file(a.config) != a.config_sha256:
        raise ValueError("external configuration digest mismatch")
    config = json.loads(a.config.read_text())
    keys = {"trusted_oleans_sha256", "checker_sha256", "image_checker_sha256",
            "elf_checker_sha256", "lean_sha256", "image_sha256", "artifact_sha256", "build_identity"}
    if set(config) != keys or not isinstance(config["build_identity"], str) or not config["build_identity"]:
        raise ValueError("invalid external target configuration")
    base = Path(__file__).resolve().parent
    checker = base / "lean" / "CheckScoped.lean"
    image_checker = base / "lean" / "CheckPut16Image.lean"
    elf_checker = base / "check_put16_arm64_image.py"
    lean = a.lean_bin.resolve(strict=True)
    trusted = a.trusted_oleans.resolve(strict=True)
    image = a.image.resolve(strict=True)
    artifact = a.artifact.resolve(strict=True)
    checks = [(checker, "checker_sha256"), (image_checker, "image_checker_sha256"),
              (elf_checker, "elf_checker_sha256"), (lean, "lean_sha256"),
              (image, "image_sha256"), (artifact, "artifact_sha256")]
    for path, key in checks:
        if digest_file(path) != config[key]:
            raise ValueError(f"external digest mismatch: {key}")
    if digest_tree(trusted) != config["trusted_oleans_sha256"]:
        raise ValueError("trusted expected closure digest mismatch")
    for _, module, _ in CANDIDATES:
        if (trusted / (module + ".olean")).exists():
            raise ValueError(f"candidate module already in trusted closure: {module}")
    with tempfile.TemporaryDirectory(prefix="quic-put16-equal-") as temp:
        work = Path(temp)
        env = {"PATH": str(lean.parent) + ":/usr/bin:/bin", "HOME": temp,
               "LEAN_PATH": str(trusted) + os.pathsep + temp}
        for filename, module, replacements in CANDIDATES:
            source = (a.candidate_dir / (filename + ".lean")).read_text()
            for old, new in replacements.items():
                before = "import " + old + "\n"
                if source.count(before) != 1:
                    raise ValueError(f"unexpected candidate import: {filename}: {old}")
                source = source.replace(before, "import " + new + "\n")
            path = work / (module + ".lean")
            path.write_text(source)
            subprocess.run([str(lean), "-j", "1", "-t", "0", "-o",
                            str(work / (module + ".olean")), str(path)],
                           cwd=temp, env=env, check=True)
        subprocess.run([str(lean), "-j", "1", "-t", "0", "--run", str(checker),
                        "CandidateEqual", "Requirements.QuicPut16ARM64Equal",
                        "Quic.Put16.ARM64.equal", "Quic.Put16.ARM64.EqualExpected"],
                       cwd=temp, env=env, check=True)
        subprocess.run([str(lean), "-j", "1", "-t", "0", "--run", str(image_checker), str(image)],
                       cwd=temp, env=env, check=True)
        subprocess.run([sys.executable, str(elf_checker), str(artifact), str(image),
                        config["image_sha256"]], cwd=temp, env=env, check=True)
    print("PASS Linux ARM64 put16 target:", config["build_identity"])
    print("Caller establishment and runtime loader binding remain separate obligations.")


if __name__ == "__main__":
    main()

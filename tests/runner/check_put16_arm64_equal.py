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


# The entire target specification is externally pinned by the config digest.
# Fixed allowlisted layouts prevent a candidate from choosing its own theorem or symbol.
PUT24_SPEC = {
    "expected_module": "Requirements.QuicPut24ARM64Equal",
    "expected_name": "Quic.Put24.ARM64.EqualExpected",
    "theorem": "Quic.Put24.ARM64.equal",
    "image_definition": "Quic.Put24.ARM64.imageBytes",
    "symbol": "quic_put24", "image_size": 32, "offset": 0, "symbol_size": 32,
}
PUT24_CANDIDATES = [
    ("QuicPut24Reference", "CandidateReference", {}),
    ("QuicPut24ARM64", "CandidateCore", {"Proofs.QuicPut24Reference": "CandidateReference"}),
    ("QuicPut24ARM64Trace", "CandidateTrace", {"Proofs.QuicPut24ARM64": "CandidateCore"}),
    ("QuicPut24ARM64Contract", "CandidateContract", {"Proofs.QuicPut24ARM64Trace": "CandidateTrace"}),
    ("QuicPut24ARM64Equal", "CandidateEqual", {"Proofs.QuicPut24ARM64Contract": "CandidateContract"}),
]


def image_checker_source(spec):
    return (f"import {spec['expected_module']}\n\n"
            "def main (args : List String) : IO Unit := do\n"
            "  let [path] := args | throw (IO.userError \"usage: CheckImage IMAGE\")\n"
            "  let actual ← IO.FS.readBinFile path\n"
            f"  unless actual.data.toList == {spec['image_definition']} do\n"
            "    throw (IO.userError \"external image differs from the expected Lean program\")\n"
            "  IO.println \"PASS external image equals the expected Lean program\"\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--target", choices=("put16", "put24"), default="put16")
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
    if a.target == "put24":
        keys.add("target_spec")
        if config.get("target_spec") != PUT24_SPEC:
            raise ValueError("external target specification mismatch")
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
    checks = [(checker, "checker_sha256"), (elf_checker, "elf_checker_sha256"), (lean, "lean_sha256"),
              (image, "image_sha256"), (artifact, "artifact_sha256")]
    if a.target == "put16":
        checks.append((image_checker, "image_checker_sha256"))
    else:
        import hashlib
        if hashlib.sha256(image_checker_source(PUT24_SPEC).encode()).hexdigest() != config["image_checker_sha256"]:
            raise ValueError("external digest mismatch: image_checker_sha256")
    for path, key in checks:
        if digest_file(path) != config[key]:
            raise ValueError(f"external digest mismatch: {key}")
    if digest_tree(trusted) != config["trusted_oleans_sha256"]:
        raise ValueError("trusted expected closure digest mismatch")
    candidates = CANDIDATES if a.target == "put16" else PUT24_CANDIDATES
    for _, module, _ in candidates:
        if (trusted / (module + ".olean")).exists():
            raise ValueError(f"candidate module already in trusted closure: {module}")
    with tempfile.TemporaryDirectory(prefix="quic-put16-equal-") as temp:
        work = Path(temp)
        env = {"PATH": str(lean.parent) + ":/usr/bin:/bin", "HOME": temp,
               "LEAN_PATH": str(trusted) + os.pathsep + temp}
        for filename, module, replacements in candidates:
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
        expected_module = "Requirements.QuicPut16ARM64Equal" if a.target == "put16" else PUT24_SPEC["expected_module"]
        theorem = "Quic.Put16.ARM64.equal" if a.target == "put16" else PUT24_SPEC["theorem"]
        expected_name = "Quic.Put16.ARM64.EqualExpected" if a.target == "put16" else PUT24_SPEC["expected_name"]
        subprocess.run([str(lean), "-j", "1", "-t", "0", "--run", str(checker),
                        "CandidateEqual", expected_module, theorem, expected_name],
                       cwd=temp, env=env, check=True)
        if a.target == "put24":
            image_checker = work / "CheckImage.lean"
            image_checker.write_text(image_checker_source(PUT24_SPEC))
        subprocess.run([str(lean), "-j", "1", "-t", "0", "--run", str(image_checker), str(image)],
                       cwd=temp, env=env, check=True)
        command = [sys.executable, str(elf_checker), str(artifact), str(image), config["image_sha256"]]
        if a.target == "put24":
            command += ["--symbol", PUT24_SPEC["symbol"], "--image-size", str(PUT24_SPEC["image_size"]),
                        "--offset", str(PUT24_SPEC["offset"]), "--symbol-size", str(PUT24_SPEC["symbol_size"])]
        subprocess.run(command, cwd=temp, env=env, check=True)
    print(f"PASS Linux ARM64 {a.target} target:", config["build_identity"])
    print("Caller establishment and runtime loader binding remain separate obligations.")


if __name__ == "__main__":
    main()

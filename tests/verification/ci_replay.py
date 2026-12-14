"""Recheck registered leaf proofs on the linked runners of one CI build.

Run from the independently pinned checkout. Only the reviewed source and
model commits are elaborated. Proposed changes are inputs to byte comparisons.
"""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REVIEW = HERE.parents[1]
sys.path.insert(0, str(HERE))
import check_put16_baseline as put16
import check_put24_baseline as put24
from ci_modules import BINARIES, MODELS, Replay, digest, require

IMAGES = {
    "Put16": {
        "arm64": "61e7b0b25f15afd6d73a2e97a379c8e13aa09d3fcd777430eb62a1d12a7ebed4",
        "riscv64": "b61cb8cf53b73bba5199827e073e422378f8fa5b1f77b0308c354ac1f288653a",
        "x86_64": "3700439e0c80395cd1d57c2048913b3517581b669adb7c9390d3516d2d47238a",
    },
    "Put24": {
        "arm64": "33f3be93b6d83f3f7fee9f89be03cbbb29ef03bf88aed1b405c3e6f8863970c8",
        "riscv64": "70e383477dc665e99c7971b4087ddc42689d5f0febb23618f931b2646c5c2572",
        "x86_64": "0ced6de932f1c25da0b188d5a690d7f1cb810a9680d56ea00bd7db4abe4df4cb",
    },
}

# quic_cert_message now writes its lengths directly. The historical replay
# retains its earlier seven-call roster.
PUT24_CALLERS = {"quic_cv_message": 1, "quic_client_hello": 1,
                 "quic_server_hello": 1, "quic_server_flight": 1}


def requirements(root, function):
    text = (root / "docs/reference/node.md").read_text()
    label = "## Function " + chr(96) + function + chr(96) + "\n"
    require(text.count(label) == 1, f"missing/duplicate requirements for {function}")
    return text.split(label)[1].split("\n## ")[0]


def validate(job, args, manifest, name, driver):
    isa = args.isa
    suffix, namespace, image_name, _ = driver.MODELS[isa]
    prefix = f"Quic.{name}.{namespace}"
    module = f"Quic{name}{suffix}Baseline"
    expected, proof = "Expected." + module, "Proofs." + module
    function = "quic_" + name.lower()
    require(requirements(REVIEW, function) == requirements(args.current, function),
            f"changed requirements for {function}")
    for rel in (f"docs/formal/quic-{name.lower()}.md", f"tests/lean/Quic{name}Vectors.lean"):
        require(digest(REVIEW / rel) == digest(args.current / rel), f"changed {rel}")
    job.build(expected, expected=True)
    job.run("lean", REVIEW / f"tests/lean/Quic{name}Vectors.lean")
    model = job.out / f"{name}.bin"
    extract = job.out / "Extract.lean"
    extract.write_text(f'import {expected}\n#eval IO.FS.writeBinFile "{model.name}" '
                       f'⟨{prefix}.{image_name}.toArray⟩\n')
    job.run("lean", extract)
    require(digest(model) == IMAGES[name][isa], "reviewed model image mismatch")
    extra = {"callers": PUT24_CALLERS} if driver is put24 else {}
    placements, records = driver.bind(args, manifest, isa, prefix, model, **extra)
    require(len(records) == (1 if isa == "riscv64" else 3), "incomplete target set")
    job.build(proof)
    for record in records:
        job.run("lean", "--run", REVIEW / "tests/runner/lean/CheckScoped.lean", proof, expected,
                record["theorem"], record["expected"])
    job.run("leanchecker", "--fresh", proof)
    print(f"PASS fresh replay {proof}", flush=True)
    return [dict(record, placement=placements[record["os"] + "-" + isa]) for record in records]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("current", "imports", "lean-bin", "llvm", "artifact-root", "output"):
        parser.add_argument("--" + key, required=True, type=lambda s: Path(s).resolve())
    for key in ("source", "review", "run", "attempt"):
        parser.add_argument("--" + key, required=True)
    parser.add_argument("--isa", required=True, choices=put24.MODELS)
    args = parser.parse_args()
    for value in (args.source, args.review):
        require(re.fullmatch("[0-9a-f]{40}", value), "invalid commit id")
    args.objdump, args.nm = args.llvm / "llvm-objdump", args.llvm / "llvm-nm"
    for tool in (args.objdump, args.nm):
        require(digest(tool) == BINARIES[tool.name], "unexpected LLVM binary")
    artifacts = {}
    for target in sorted(put24.TARGETS):
        if target.split("-")[1] != args.isa:
            continue
        name = "runner.exe" if target.startswith("windows-") else "runner"
        path = args.artifact_root / target / name
        require(path.is_file() and not path.is_symlink(), f"missing linked artifact {target}")
        artifacts[target] = dict(path=f"{target}/{name}", sha256=digest(path), size=path.stat().st_size)
    manifest = dict(source_commit=args.source, artifacts=artifacts, tools=BINARIES)
    with tempfile.TemporaryDirectory() as temp:
        job = Replay(Path(temp), REVIEW, args.current, args.imports, args.lean_bin)
        records = []
        for name, driver in (("Put16", put16), ("Put24", put24)):
            records.extend(validate(job, args, manifest, name, driver))
        evidence = dict(source=args.source, review=args.review, run=args.run, attempt=args.attempt,
                        isa=args.isa, records=records, modules=job.sources, tools=BINARIES, models=MODELS)
    with args.output.open("x") as f:
        json.dump(evidence, f, indent=2, sort_keys=True)
    print(f"PASS {args.isa} checked {len(records)} target-qualified equal statements")


if __name__ == "__main__":
    main()

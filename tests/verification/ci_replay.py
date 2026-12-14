"""Recheck registered leaf proofs on the linked runners of one CI build.

Run from the independently pinned checkout. Only the reviewed source and
model commits are elaborated. Proposed changes are inputs to byte comparisons.
"""
import argparse
import ast
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REVIEW = HERE.parents[1]
sys.path.insert(0, str(HERE))
import check_put16_baseline as put16
import check_put24_baseline as put24
import check_get24_baseline as get24
import check_rd8_baseline as rd8
import check_rd16_baseline as rd16
import check_rd24_baseline as rd24
import check_vlen_baseline as vlen
import check_vput2_baseline as vput2
import check_ring_free_baseline as ring_free
import check_elicit_baseline as elicit
import check_stream_reset_acked_baseline as reset_acked
from ci_modules import BINARIES, MODELS, Replay, digest, require

IMAGES = {
    "Elicit": {
        "arm64": "7b58eac0955cf60c7ba6e85f06c673866fbc1bfb36a5a69984895b898e604f2f",
        "riscv64": "7bd2b56ac60b2e17ec4f8736d88202455df0a844ef1d6cbd95b6f863a626f9b9",
        "x86_64": "702f47b76cbaf10e262c67f4f2d925f8526489c34b8d7cefca45413c7f3ee49e",
    },
    "StreamResetAcked": {
        "arm64": "6763a639702dd06f4f900a5a12a61088333562b548a9c9d8445b3be47353867b",
        "riscv64": "2ed1f47e4f3933b66e02ce46d7bea92d07bf8ca3c46fa883652078a36eb51660",
        "x86_64": "1eb9efde72f44ec771e69a7b3cd3f580cd843a745137dbe5467db41f5d4a1ee7",
    },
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
    "Get24": {
        "arm64": "b492da7141756e40a84a6703e856d7fad731d8ad47191e4824904eeafa93bea7",
        "riscv64": "f66c471a33b257e11fdbb5ef4464789f2df7dc4d6d3237d9c81933295f1b12c5",
        "x86_64": "55150e8b547290305fddaf1598cf95cae01d6ba8c5fdde0d382a29f7e2774859"
    },
    "Rd8": {
        "arm64": "3faf56453992ca82dcd96c90c9ca998f075080d9cb4de350bf7aa1f58b1125a2",
        "riscv64": "9fd1613dc205a73fc52349031105aecb6c3d641408299e75800e9dbb313b74fd",
        "x86_64": "0d4f40f18730ef8d3490a6a9c20e78a16372f39d2ac40cc14bc92d5edea0d999"
    },
    "Rd16": {
        "arm64": "d2d400ecce206962445eb103b5aaeedfda57dc26abb80a47be7f1afab092e27d",
        "riscv64": "16fe6e7f0fd2e0cbd6f9fe2ae118a7e32e93df6231fad2375d81de63dc2edac1",
        "x86_64": "2a5ea0c8c0f2bc8c4f7b201799f13e1fa39f47384ed8a4905a533fea078a59cc"
    },
    "Rd24": {
        "arm64": "7817d37e12abdab88344eae257d43e8592f6f35ebc76bfe424669cd6d96a20cc",
        "riscv64": "77a7c6fa8dc94b6daba068ec847ce7cf38313429a8ccc5e34c6c061f163a0c39",
        "x86_64": "50b42837b2199215d81dcc6ef34fe93fbd92ed07351ccd94f1874304270cce03"
    },
    "Vlen": {
        "arm64": "2a91f02f9f749499465b6199feff1a5d51400386a4d88b2ac32bb1dd0f61087d",
        "riscv64": "d6502ee0914348f7ed16e4b34f2f7c800057742e35d448ab03f7796c7690615a",
        "x86_64": "5e34c3d38e2e56ad8420e1f9f0e3979615d63c7c4506ad8b30d5fa708fec9dec"
    },
    "Vput2": {
        "arm64": "1a487289810debebd308e133d0699a4eaec097a9e13548f8bd859cb3a137765f",
        "riscv64": "d46628110ebe4a14991dc5c69cc0c0c72f8f6553816a71520736c869aac558bd",
        "x86_64": "151663fd13b9dd343df779d25417a263c7d2efb29de9f09597b516e0a96e5142"
    },
    "RingFree": {
        "arm64": "6e5c3527ad5c302a05fb18205ecd873769f00329cc8bd4a02195b85d0ca097ee",
        "riscv64": "34333c397464887f78bf3cda74062c8bc5388c1a8864531a34a288ca3749be93",
        "x86_64": "6fb1e16b0d8c20978d17fbfa17d88e132434168117f1592f0ded1ca0aa07bea9"
    },
}

# Driver, requirements document, and separately executable reference vectors.
LEAVES = {
    "Elicit": (elicit, "packets", True),
    "StreamResetAcked": (reset_acked, "streams", True),
    "Put16": (put16, "node", True),
    "Put24": (put24, "node", True),
    "Get24": (get24, "node", False),
    "Rd8": (rd8, "tls", False),
    "Rd16": (rd16, "tls", False),
    "Rd24": (rd24, "tls", False),
    "Vlen": (vlen, "node", False),
    "Vput2": (vput2, "node", False),
    "RingFree": (ring_free, "recovery", True),
}


def symbol(name):
    return "quic_" + re.sub(r"(?<!^)[A-Z]", r"_\g<0>", name).lower()


# quic_cert_message now writes its lengths directly. The historical replay
# retains its earlier seven-call roster.
PUT24_CALLERS = {"quic_cv_message": 1, "quic_client_hello": 1,
                 "quic_server_hello": 1, "quic_server_flight": 1}


def requirements(root, function, section):
    text = (root / f"docs/reference/{section}.md").read_text()
    label = "## Function " + chr(96) + function + chr(96) + "\n"
    require(text.count(label) == 1, f"missing/duplicate requirements for {function}")
    return text.split(label)[1].split("\n## ")[0]


def bind(args, manifest, name, driver, prefix, model):
    # All readers check loaded bytes, mappings, relocations and incoming branches.
    function = symbol(name)
    sha = digest(model)
    records = []
    for target, artifact in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / artifact["path"]
        require(path.stat().st_size == artifact["size"] and digest(path) == artifact["sha256"],
                f"changed artifact {target}")
        inputs = args.objdump, path, target, model.read_bytes(), sha
        if driver in (elicit, reset_acked):
            incoming = ast.literal_eval((model.parent / f"{name}-{target}.txt").read_text())
            placement = driver.check(*inputs, incoming)
        elif driver is get24:
            placement = put24.check(*inputs, callers={"quic_tls_feed": 1}, symbol_name=function)
        elif driver is put24:
            placement = put24.check(*inputs, callers=PUT24_CALLERS)
        else:
            placement = driver.check(*inputs)
        records.append(dict(function=function, proof="equal", isa=isa, os=system,
                            boundary=placement["format"] + "/core", source_commit=args.source,
                            artifact_sha256=artifact["sha256"], linked_entry=placement["entry"],
                            call_count=len(placement["calls"]), image_sha256=sha, placement=placement,
                            expected=f"{prefix}.{system.capitalize()}Expected",
                            theorem=f"{prefix}.{system}_equal"))
    if args.isa == "x86_64":
        artifact = manifest["artifacts"]["linux-x86_64"]
        stem = function.removeprefix("quic_")
        if driver is reset_acked:
            stem = stem.replace("_", "-")
        mapping = HERE / (stem + "-x86_64-llvm23.json")
        command = [sys.executable, "-I", HERE / "check_x86_llvm_binding.py", "--linked"]
        for label, path, pin in (
            ("object", args.artifact_root / artifact["path"], artifact["sha256"]),
            ("image", model, sha),
            ("mapping", mapping, digest(mapping)),
            ("objdump", args.objdump, BINARIES["llvm-objdump"]),
            ("nm", args.nm, BINARIES["llvm-nm"]),
        ):
            command.extend([f"--{label}", path, f"--{label}-sha256", pin])
        subprocess.run(command, check=True)
    return records


def validate(job, args, manifest, name):
    driver, section, vectors = LEAVES[name]
    isa = args.isa
    suffix, namespace, image_name, _ = driver.MODELS[isa]
    prefix = f"Quic.{name}.{namespace}"
    module = f"Quic{name}{suffix}Baseline"
    expected, proof = "Expected." + module, "Proofs." + module
    function = symbol(name)
    require(requirements(REVIEW, function, section) == requirements(args.current, function, section),
            f"changed requirements for {function}")
    inputs = [f"docs/formal/{function.replace('_', '-')}.md", "include/quic.inc",
              "lean/Imports/ethlib.lock.json"]
    if driver in (ring_free, elicit, reset_acked):
        inputs.append("include/state.inc")
    if vectors:
        inputs.append(f"tests/lean/Quic{name}Vectors.lean")
    for rel in inputs:
        require(digest(REVIEW / rel) == digest(args.current / rel), f"changed {rel}")
    job.build(expected, expected=True)
    if vectors:
        job.run("lean", REVIEW / f"tests/lean/Quic{name}Vectors.lean")
    model = job.out / f"{name}.bin"
    extract = job.out / "Extract.lean"
    extract.write_text(f'import {expected}\n#eval IO.FS.writeBinFile "{model.name}" '
                       f'⟨{prefix}.{image_name}.toArray⟩\n')
    if driver in (elicit, reset_acked):
        with extract.open("a") as f:
            for target in manifest["artifacts"]:
                profile = driver.PROFILE[target]
                f.write(f'#eval IO.FS.writeFile "{name}-{target}.txt" (reprStr '
                        f'(Quic.{name}.Registered.incoming .{profile}))\n')
    job.run("lean", extract)
    require(digest(model) == IMAGES[name][isa], "reviewed model image mismatch")
    records = bind(args, manifest, name, driver, prefix, model)
    require(len(records) == (1 if isa == "riscv64" else 3), "incomplete target set")
    job.build(proof)
    for record in records:
        job.run("lean", "--run", REVIEW / "tests/runner/lean/CheckScoped.lean", proof, expected,
                record["theorem"], record["expected"])
    print(f"PASS exact statements and axiom closure {proof}", flush=True)
    return proof, records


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
        proofs = []
        require(LEAVES.keys() == IMAGES.keys(), "inconsistent registration")
        for name in LEAVES:
            proof, targets = validate(job, args, manifest, name)
            proofs.append(proof)
            records.extend(targets)
        # Replay the union in one empty kernel. The ISA dependencies are
        # shared, while each theorem's provider and type were checked above.
        combined = job.out / "RegisteredProofs.lean"
        combined.write_text("".join(f"import {module}\n" for module in proofs))
        job.run("lean", "-o", "RegisteredProofs.olean", combined.name)
        job.run("leanchecker", "--fresh", "RegisteredProofs")
        print(f"PASS fresh kernel for {len(proofs)} proof modules", flush=True)
        evidence = dict(source=args.source, review=args.review, run=args.run, attempt=args.attempt,
                        isa=args.isa, records=records, modules=job.sources, tools=BINARIES, models=MODELS)
    with args.output.open("x") as f:
        json.dump(evidence, f, indent=2, sort_keys=True)
    print(f"PASS {args.isa} checked {len(records)} target-qualified equal statements")


if __name__ == "__main__":
    main()

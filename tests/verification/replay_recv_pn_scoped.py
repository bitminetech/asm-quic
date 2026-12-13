#!/usr/bin/env python3
"""Rebuild and replay the sealed quic_recv_pn statement and candidate."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path


PROFILES = {
    "arm64": ("ARM64", "put24-arm64-f237434", ("linux", "macos", "windows"), "Arm"),
    "x86_64": ("X86_64", "put24-x86-3a1ce9d", ("linux", "macos", "windows"), "X86"),
    "riscv64": ("RISCV64", "put24-riscv64-4d891dd", ("linux",), "RV"),
}
MANIFEST_SHA = {
    "recv-pn": "9f94c6c7c15c0ce0e7b4fe356df44db98515f87b13c8dee6198ecaa25b0f2605",
    "range-insert": "73c1b479d400ae870b7686ced110169b1ad05a0a869b1bae96cfd34ba2bc3467",
    "range-remove": "5ce38cc7afe95baf16e73e16f937d16dc130960c91a8bb3a6c8d0ef70373d837",
}


def check_sha(path, expected):
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise RuntimeError(f"{path}: expected SHA256 {expected}, got {actual}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("isa", choices=PROFILES)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("lean_bin", type=Path)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[2]
    evidence = args.evidence.resolve()
    trusted = evidence / "trusted"
    suffix, isa_pin, systems, profile_suffix = PROFILES[args.isa]
    if args.isa == "riscv64":
        archive = trusted / "recv-pn-riscv64-1851ec1/source.tar"
        digest = "aae6ebb773c648b7e75cbd73a5a2d2feda566f62b58a32ac25a02db107c3d7a1"
    else:
        archive = trusted / "recv-pn-expected-ad4f3fd/source.tar"
        digest = "d03ff31f1f790db3cf2f4b2af99f2a82090bfb35ea94a3fbc1c6a0f18542fe40"
    check_sha(archive, digest)
    out = Path(tempfile.mkdtemp(prefix=f"recv-pn-{args.isa}-"))
    print(f"Replay directory {out}", flush=True)
    lean = (args.lean_bin / "lean").resolve()
    checker = (args.lean_bin / "leanchecker").resolve()
    libraries = trusted / isa_pin / "oleans"
    oleans = out / "oleans"
    oleans.mkdir()
    env = dict(os.environ, LEAN_PATH=f"{oleans}:{libraries}", PATH=f"{lean.parent}:{os.environ.get('PATH', '')}")

    def run(*command, timeout=240):
        return subprocess.run(command, cwd=out, env=env, timeout=timeout, check=True)

    run(lean, "--version")
    run("tar", "-xf", archive)
    sealed = out / "lean"
    built = set()

    def build(module, sealed_only):
        if module in built:
            return
        name = module.replace(".", "/") + ".lean"
        source = sealed / name
        local = repo / "lean" / name
        if source.exists():
            if source.read_bytes() != local.read_bytes():
                raise RuntimeError(f"Candidate differs from sealed source {source.relative_to(out)}")
        else:
            if sealed_only:
                if local.exists():
                    raise RuntimeError(f"Unsealed dependency {module}")
                return
            if not local.exists():
                return
            source = local
        for dependency in re.findall(r"^\s*(?:public\s+)?import\s+([\w.]+)", source.read_text(), re.MULTILINE):
            build(dependency, sealed_only)
        destination = oleans / (module.replace(".", "/") + ".olean")
        destination.parent.mkdir(parents=True, exist_ok=True)
        if source.is_relative_to(repo):
            copied = out / "candidate" / name
            copied.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, copied)
            source = copied
        print(f"Building {module}", flush=True)
        run(lean, "-M", "6000", "-s", "262144", "-DmaxHeartbeats=8000000", "-o", destination, source.relative_to(out))
        built.add(module)

    expected = f"Expected.QuicRecvPN{suffix}"
    proof = f"Proofs.QuicRecvPN{suffix}Baseline"
    build(expected, True)
    expected_artifacts = {
        f: hashlib.sha256(f.read_bytes()).hexdigest() for f in oleans.rglob("*.olean")
    }
    build(proof, False)
    for artifact, digest in expected_artifacts.items():
        check_sha(artifact, digest)
    shutil.copy2(repo / "tests/runner/lean/CheckScoped.lean", out / "CheckScoped.lean")
    for system in systems:
        namespace = f"Quic.RecvPN.{suffix}"
        run(lean, "--run", "CheckScoped.lean", proof, expected,
            f"{namespace}.{system}_equal", f"{namespace}.{system.capitalize()}Expected")
    run(checker, "--fresh", proof, timeout=600)
    print(f"PASS fresh kernel replay {proof}", flush=True)

    manifests = {}
    for name, digest in MANIFEST_SHA.items():
        path = evidence / "integration" / f"quic-{name}-linked-7e5a728.json"
        check_sha(path, digest)
        manifests[name] = json.loads(path.read_text())

    profile_literal = ", ".join(f'("{system}-{args.isa}", .{system}{profile_suffix})' for system in systems)
    (out / "Image.lean").write_text(f"""import Expected.QuicRecvPNLinked
open Quic.RecvPN.Linked
open Quic.Put24.Contract (Profile)
def main : IO Unit := do
  let profiles : List (String × Profile) := [{profile_literal}]
  for (name, p) in profiles do
    let b := binding p
    IO.FS.writeFile (name ++ ".binding") s!"{{b.entry.toNat}} {{b.insertEntry.toNat}} {{b.removeEntry.toNat}} {{b.callerPrefix}} {{b.callerCall.toNat}} {{b.insertCall.toNat}} {{b.removeCall.toNat}}"
    for (part, bytes) in [("recv-pn", (recvCode p).bytes), ("range-insert", (insertCode p).bytes),
        ("range-remove", (removeCode p).bytes), ("caller", callerCode p)] do
      IO.FS.writeBinFile (name ++ "." ++ part) ⟨bytes.toArray⟩
""")
    run(lean, "--run", "Image.lean")
    for system in systems:
        profile = f"{system}-{args.isa}"
        recv = manifests["recv-pn"][profile]
        entry, insert, remove, prefix, caller, insert_site, remove_site = (
            int(value) for value in (out / f"{profile}.binding").read_text().split()
        )
        assert entry == recv["entry"]
        for name, manifest in manifests.items():
            record = manifest[profile]
            bytes_ = (out / f"{profile}.{name}").read_bytes()
            assert bytes_ == bytes.fromhex(record["image"] + record["padding"])
            images = trusted / f"quic-{name}-images-7e5a728"
            assert (images / f"{profile}.bin").read_bytes() == bytes.fromhex(record["image"])
            if record["padding"]:
                assert (images / f"{profile}-fetch.bin").read_bytes() == bytes_
        assert len(recv["calls"]) == 1 and len(recv["nested"]) == 2
        edge = recv["calls"][0]
        assert edge["caller"] == "quic_packet_in" and edge["site"] == caller
        cursor = caller - prefix
        window = bytearray()
        for site, instruction in edge["argument_setup"]:
            assert site == cursor
            raw = bytes.fromhex(instruction)
            window.extend(raw)
            cursor += len(raw)
        assert cursor == caller
        window.extend(bytes.fromhex(edge["bytes"] + edge["continuation"]))
        assert (out / f"{profile}.caller").read_bytes() == window
        raw = (out / f"{profile}.recv-pn").read_bytes()
        for name, site, target in (("range-insert", insert_site, insert), ("range-remove", remove_site, remove)):
            local = manifests[name][profile]
            nested = next(n for n in recv["nested"] if n["callee"] == f"quic_{name.replace('-', '_')}")
            assert nested["site"] == site and nested["target"] == target == local["entry"]
            edge_bytes = bytes.fromhex(nested["bytes"] + nested["continuation"])
            assert raw[site - entry:site - entry + len(edge_bytes)] == edge_bytes
            assert nested["image_sha256"] == local["image_sha256"]
        print(f"PASS wrapper, both helpers and incoming edge {profile}", flush=True)


if __name__ == "__main__":
    main()

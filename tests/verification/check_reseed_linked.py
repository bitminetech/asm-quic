"""Bind quic_reseed, its quic_step call site and the full SHA-256 image."""
import ast
import subprocess

from check_registered_leaves import LABEL, PROFILES, measure, ranges
from ci_modules import digest, require


def extract(job, isa):
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "ReseedMap.lean"
    code = f"""import Expected.QuicReseed{arch}Registered
open Quic.Reseed.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target, profile in profiles.items():
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.Reseed.{arch}.registered{os}"
        code += f'''
#eval IO.FS.writeBinFile "{target}.wrapper" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeBinFile "{target}.sha" ⟨({instance}).sha.toArray⟩
#eval IO.FS.writeFile "{target}.reseedmap" (reprStr (let m := linkMap .{profile}
  (sites .{profile}, m.entry.toNat, (child .{profile}).toNat, edge m.nested, [edge m.incoming])))
'''
    src.write_text(code)
    job.run("lean", src)
    return job.out / f"linux-{isa}.wrapper", {
        k: ast.literal_eval((job.out / f"{k}.reseedmap").read_text()) for k in profiles}


def check(args, manifest, model, registrations):
    pins = {
        "arm64": "8c341cfdb8ad9f28a3c84008c8993ba79f1059ac316539aee04885fcbb174744",
        "x86_64": "b022387787ecadcf7a4b1bdd10decabaa2cabff7ccfa158e2b24d5f1775a3a31",
        "riscv64": "fedb577802d60a6a606fff69f6c51e418af8dcd7b35f114f3712f3601bde19d8",
    }
    placements = {}
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        wrapper = model.parent / f"{target}.wrapper"
        sha = model.parent / f"{target}.sha"
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        require(digest(sha) == pins[isa], "unreviewed SHA-256 model")
        sites, entry, child, nested, callers = registrations[target]
        pc, setup, call, resume = nested
        data = wrapper.read_bytes()
        off = pc - entry
        start, end = off - len(setup), off + len(call)
        require(setup and resume and all(i in sites for i in (start, off, end, end + len(resume))),
                "unaligned SHA-256 call window")
        require(data[start:end + len(resume)] == bytes(setup + call + resume), "wrong SHA-256 call")
        symbol = "_crypto_sha256" if system == "macos" else "crypto_sha256"
        labels = [int(m[1], 16) for line in subprocess.check_output([args.objdump, "-d", path],
                  text=True).splitlines() if (m := LABEL.fullmatch(line)) and m[2] == symbol]
        require(labels == [child], "wrong or ambiguous crypto_sha256 symbol")
        code_size = {"arm64": 604, "x86_64": 0x385, "riscv64": 0x416}[isa]
        ranges(args.objdump, path, target, sha.read_bytes()[:code_size], child, symbol=symbol)
        reg = [(entry, site, op, after) for site, _, op, after in callers]
        setups = {site: bytes(head) for site, head, _, _ in callers}
        row = measure(args.objdump, path, target, data, digest(wrapper), "Reseed",
                      sites, reg, setups=setups, nested={pc: child}, children=[(child, sha.read_bytes())])
        row["sha256_call"] = dict(entry=hex(child), site=hex(pc), setup=bytes(setup).hex(),
                                  call=bytes(call).hex(), resume=bytes(resume).hex(),
                                  image_sha256=digest(sha), size=sha.stat().st_size)
        placements[target] = row
    return placements

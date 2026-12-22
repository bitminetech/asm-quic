"""Bind quic_random, all incoming calls, quic_copy and the full SHA-256 image."""
import ast
import hashlib
import subprocess

from check_registered_leaves import LABEL, PROFILES, measure, ranges
from check_copy_linked import IMAGE_DIGEST
from ci_modules import digest, require


def extract(job, isa):
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "RandomMap.lean"
    code = f"""import Expected.QuicRandom{arch}Registered
open Quic.Random.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target, profile in profiles.items():
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.Random.{arch}.registered{os}"
        code += f'''
#eval IO.FS.writeBinFile "{target}.wrapper" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeBinFile "{target}.copy" ⟨({instance}).copy.toArray⟩
#eval IO.FS.writeBinFile "{target}.sha" ⟨({instance}).sha.toArray⟩
#eval IO.FS.writeFile "{target}.randommap" (reprStr (let m := linkMap .{profile}
  (sites .{profile}, m.entry.toNat, (child .{profile}).toNat, edge m.hash, m.incoming.map edge,
   m.copyEntry.toNat, [edge m.copySite])))
'''
    src.write_text(code)
    job.run("lean", src)
    return job.out / f"linux-{isa}.wrapper", {
        k: ast.literal_eval((job.out / f"{k}.randommap").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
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
        sites, entry, child, nested, callers, copy_entry, [copy_site] = registrations[target]
        require(len(callers) == 8, "unexpected random caller count")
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
        copy = (model.parent / f"{target}.copy").read_bytes()
        padding = b"\x01\0" if isa == "riscv64" else b""
        size = len(copy) - len(padding)
        require(copy[size:] == padding and hashlib.sha256(copy[:size]).hexdigest() == IMAGE_DIGEST[isa],
                "unexpected copy fetch image")
        matches = [r for r in records if r["function"] == "quic_copy" and r["isa"] == isa and r["os"] == system]
        require(len(matches) == 1, "missing unique quic_copy proof")
        prior, = matches
        require(prior["proof"] == "equal" and prior["source_commit"] == args.source and
                prior["artifact_sha256"] == info["sha256"] and int(prior["linked_entry"], 16) == copy_entry,
                "quic_copy build or address differs")
        edges = [e for e in prior["placement"]["calls"] if e["caller"] == "quic_random"]
        require(len(edges) == 1, "missing unique random call to quic_copy")
        edge, = edges
        site, head, raw, after = copy_site
        first = site - entry - len(head)
        last = site - entry + len(raw)
        require(head and after and all(i in sites for i in (first, site-entry, last, last+len(after))),
                "unaligned quic_copy call window")
        require(copy_entry + edge["offset"] == site and bytes.fromhex(edge["bytes"]) == bytes(raw) and
                bytes.fromhex(edge["continuation_bytes"]) == bytes(after) and
                data[first:last+len(after)] == bytes(head + raw + after), "wrong quic_copy call")
        reg = [(entry, site, op, after) for site, _, op, after in callers]
        setups = {site: bytes(head) for site, head, _, _ in callers}
        row = measure(args.objdump, path, target, data, digest(wrapper), "Random",
                      sites, reg, setups=setups, nested={pc: child, site: copy_entry},
                      children=[(child, sha.read_bytes()), (copy_entry, copy)])
        row["copy_call"] = dict(entry=hex(copy_entry), site=hex(site), setup=bytes(head).hex(),
                                call=bytes(raw).hex(), resume=bytes(after).hex(),
                                image_sha256=IMAGE_DIGEST[isa], fetch_padding=padding.hex())
        row["sha256_call"] = dict(entry=hex(child), site=hex(pc), setup=bytes(setup).hex(),
                                  call=bytes(call).hex(), resume=bytes(resume).hex(),
                                  image_sha256=digest(sha), size=sha.stat().st_size)
        placements[target] = row
    return placements

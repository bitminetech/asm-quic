"""Bind the six packet-key callers, label bytes and three Expand-Label calls to their target records."""
import ast

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "DeriveKeysMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicDeriveKeys{arch}Registered
open Quic.DeriveKeys.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.DeriveKeys.{arch}.registered{os}"
        profile = f"({instance}).profile"
        code += f'''
#eval IO.FS.writeBinFile "{target}.derive" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.derive-map" (reprStr (let m := linkMap {profile}
  (sites {profile}, m.entry.toNat, m.callers.map edge, m.calls.map edge,
   (Quic.ExpandLabel.Registered.linkMap {profile}).entry.toNat, m.literals.toNat,
   Quic.DeriveKeys.labels.map UInt8.toNat)))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.derive"
    for target in profiles:
        require(digest(job.out / f"{target}.derive") == digest(image), "derive_keys image differs")
    return image, {k: ast.literal_eval((job.out / f"{k}.derive-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, calls, dest, pool, literals = registrations[target]
        require(len(callers) == 6 and len(calls) == 3, "unexpected derive_keys call count")
        require(bytes(literals) == b"quic keyquic ivquic hp", "wrong packet labels")
        require(pool == entry + {"arm64": 4782, "x86_64": 4230, "riscv64": 4150}[isa],
                "wrong label placement")
        name = "quic_expand_label"
        rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
        require(len(rows) == 1, f"missing unique {name} registration")
        row, = rows
        require(row["proof"] == "equal" and row["source_commit"] == args.source and
                row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == dest,
                f"wrong {name} build or placement")
        edges = [c for c in row["placement"]["calls"] if c["caller"] == "quic_derive_keys"]
        require(len(edges) == 3, "wrong number of registered expansion calls")
        nested = {}
        for (pc, setup, raw, after), edge in zip(calls, edges, strict=True):
            off = pc - entry
            start, end = off - len(setup), off + len(raw)
            require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                    "misaligned call window")
            require(data[start:end + len(after)] == bytes(setup + raw + after), "call window differs")
            site = int(edge["site"], 16)
            require(site == pc and bytes.fromhex(edge["bytes"]) == bytes(raw) and
                    bytes.fromhex(edge["continuation_bytes"]) == bytes(after), f"wrong {name} call")
            require(int(edge["continuation"], 16) == entry + end and
                    bytes.fromhex(edge["setup_bytes"]).endswith(bytes(setup)) and
                    bytes.fromhex(edge["continuation_span"]).startswith(bytes(after)),
                    f"{name} caller disagrees with the registered window")
            nested[pc] = dest
        require(len(nested) == 3, "duplicate call site")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "DeriveKeys",
                                     sites, reg, setups=setups, nested=nested,
                                     children=[(pool, bytes(literals))])
    return placements

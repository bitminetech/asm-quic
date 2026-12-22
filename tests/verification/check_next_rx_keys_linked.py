"""Bind the next-phase key update, both nested calls and the update label."""
import ast

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "NextRxKeysMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicNextRxKeys{arch}Registered
open Quic.NextRxKeys.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.NextRxKeys.{arch}.registered{os}"
        profile = f"({instance}).profile"
        code += f'''
#eval IO.FS.writeBinFile "{target}.nextrx" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.nextrx-map" (reprStr (let m := linkMap {profile}
  (sites {profile}, m.entry.toNat, m.callers.map edge, m.calls.map edge,
   (Quic.ExpandLabel.Registered.linkMap {profile}).entry.toNat,
   (Quic.DeriveKeys.Registered.linkMap {profile}).entry.toNat, m.literal.toNat,
   Quic.NextRxKeys.label.map UInt8.toNat)))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.nextrx"
    for target in profiles:
        require(digest(job.out / f"{target}.nextrx") == digest(image), "next_rx_keys image differs")
    return image, {k: ast.literal_eval((job.out / f"{k}.nextrx-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, calls, expand, derive, literal, label = registrations[target]
        require(len(callers) == 2 and len(calls) == 2, "unexpected next_rx_keys call count")
        require(bytes(label) == b"quic ku", "wrong update label")
        require(literal == entry + {"x86_64": 18111, "arm64": 17343, "riscv64": 13983}[isa],
                "wrong update label address")
        nested = {}
        children = [("quic_expand_label", expand), ("quic_derive_keys", derive)]
        for (pc, setup, raw, after), (name, dest) in zip(calls, children, strict=True):
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == dest,
                    f"wrong {name} build or placement")
            edges = [c for c in row["placement"]["calls"] if c["caller"] == "quic_next_rx_keys"]
            require(len(edges) == 1, f"wrong number of {name} calls")
            edge, = edges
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
        require(len(nested) == 2, "duplicate call site")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "NextRxKeys",
                                     sites, reg, setups=setups, nested=nested,
                                     children=[(literal, bytes(label))])
    return placements

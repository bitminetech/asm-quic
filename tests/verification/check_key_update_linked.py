"""Bind both key update callers, all six outgoing sites and the update label."""
import ast

from check_copy_linked import IMAGE_DIGEST as COPY
from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "KeyUpdateMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicKeyUpdate{arch}Registered
open Quic.KeyUpdate.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.KeyUpdate.{arch}.registered{os}"
        profile = f"({instance}).profile"
        code += f'''
#eval IO.FS.writeBinFile "{target}.keyupdate" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.keyupdate-map" (reprStr (let m := linkMap {profile}
  (sites {profile}, m.entry.toNat, m.callers.map edge, m.calls.map edge,
   (Quic.ExpandLabel.Registered.linkMap {profile}).copyEntry.toNat,
   (Quic.ExpandLabel.Registered.linkMap {profile}).entry.toNat,
   (Quic.DeriveKeys.Registered.linkMap {profile}).entry.toNat,
   (Quic.NextRxKeys.Registered.linkMap {profile}).entry.toNat, m.literal.toNat,
   Quic.NextRxKeys.label.map UInt8.toNat)))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.keyupdate"
    for target in profiles:
        require(digest(job.out / f"{target}.keyupdate") == digest(image), "key_update image differs")
    return image, {k: ast.literal_eval((job.out / f"{k}.keyupdate-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, calls, copy, expand, derive, upcoming, literal, label = registrations[target]
        require(len(callers) == 2 and len(calls) == 6, "unexpected key_update call count")
        require(bytes(label) == b"quic ku", "wrong key update label")
        require(literal == entry + {"x86_64": 17983, "arm64": 17199, "riscv64": 13839}[isa],
                "wrong key update label address")
        nested = {}
        children = [("quic_copy", copy), ("quic_copy", copy), ("quic_expand_label", expand),
                    ("quic_copy", copy), ("quic_derive_keys", derive), ("quic_next_rx_keys", upcoming)]
        for (pc, setup, raw, after), (name, dest) in zip(calls, children, strict=True):
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == dest,
                    f"wrong {name} build or placement")
            edges = [c for c in row["placement"]["calls"] if c["caller"] == "quic_key_update"]
            require(len(edges) == (3 if name == "quic_copy" else 1), f"wrong number of {name} calls")
            off = pc - entry
            start, end = off - len(setup), off + len(raw)
            require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                    "misaligned call window")
            require(data[start:end + len(after)] == bytes(setup + raw + after), "call window differs")
            if name == "quic_copy":
                edge, = (c for c in edges if dest + c["offset"] == pc)
                require(row["image_sha256"] == COPY[isa] and bytes.fromhex(edge["bytes"]) == bytes(raw) and
                        bytes.fromhex(edge["continuation_bytes"]) == bytes(after), "wrong quic_copy image or call")
                nested[pc] = dest
                continue
            edge, = edges
            site = int(edge["site"], 16)
            require(site == pc and bytes.fromhex(edge["bytes"]) == bytes(raw) and
                    bytes.fromhex(edge["continuation_bytes"]) == bytes(after), f"wrong {name} call")
            require(int(edge["continuation"], 16) == entry + end and
                    bytes.fromhex(edge["setup_bytes"]).endswith(bytes(setup)) and
                    bytes.fromhex(edge["continuation_span"]).startswith(bytes(after)),
                    f"{name} caller disagrees with the registered window")
            nested[pc] = dest
        require(len(nested) == 6, "duplicate call site")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "KeyUpdate",
                                     sites, reg, setups=setups, nested=nested,
                                     children=[(literal, bytes(label))])
    return placements

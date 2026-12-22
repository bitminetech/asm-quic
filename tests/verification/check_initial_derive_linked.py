"""Bind the Initial key derivation, literal pool, two incoming calls and seven nested calls."""
import ast
import hashlib

import check_hkdf_dependency as hkdf
from check_copy_linked import IMAGE_DIGEST as COPY

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    hkdf.extract(job, isa)
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "InitialDeriveMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicInitialDerive{arch}Registered
open Quic.InitialDerive.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.InitialDerive.{arch}.registered{os}"
        profile = f"({instance}).profile"
        code += f'''
#eval IO.FS.writeBinFile "{target}.initial" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.initial-map" (reprStr (let m := linkMap {profile}
  (sites {profile}, m.entry.toNat, m.callers.map edge, m.calls.map edge,
   (Quic.ExpandLabel.Registered.linkMap {profile}).entry.toNat, (Quic.DeriveKeys.Registered.linkMap {profile}).entry.toNat,
   (Quic.HkdfExtract.Registered.linkMap {profile}).copyEntry.toNat,
   (Quic.HkdfExtract.Registered.linkMap {profile}).extractEntry.toNat,
   m.pool.toNat, Quic.InitialDerive.literals.map UInt8.toNat)))
'''
    src.write_text(code)
    job.run("lean", src)
    return job.out / f"linux-{isa}.initial", {
        k: ast.literal_eval((job.out / f"{k}.initial-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    table = hkdf.read(model.parent / "hkdf.dep", args.isa)
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        wrapper = model.parent / f"{target}.initial"
        data = wrapper.read_bytes()
        sites, entry, callers, calls, expand, derive, copy, extract_pc, pool, literals = registrations[target]
        require(len(callers) == 2 and len(calls) == 7, "unexpected Initial call count")
        salt = bytes.fromhex("38762cf7f55934b34d179ae6a4c80cadccbb7f0a")
        require(bytes(literals) == salt + b"client inserver inquic keyquic ivquic hp", "wrong Initial constants")
        require(pool == entry + {"arm64": 4472, "x86_64": 3952, "riscv64": 3872}[isa],
                "wrong Initial literal placement")
        dep = hkdf.check(args.objdump, path, target, table)
        require(extract_pc == dep["crypto_hkdf_extract"][0], "wrong linked HKDF-Extract entry")
        nested = {}
        for (pc, setup, raw, after), dest in zip(calls, (copy, copy, extract_pc, expand, derive, expand, derive),
                                                 strict=True):
            off = pc - entry
            start, end = off - len(setup), off + len(raw)
            require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                    "misaligned call window")
            require(data[start:end + len(after)] == bytes(setup + raw + after), "call window differs")
            nested[pc] = dest
        require(len(nested) == 7, "duplicate call site")
        for name, dest, pair in (("quic_copy", copy, calls[:2]), ("quic_expand_label", expand, calls[3::2]),
                                 ("quic_derive_keys", derive, calls[4::2])):
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == dest,
                    f"wrong {name} build or placement")
            edges = [c for c in row["placement"]["calls"] if c["caller"] == "quic_initial_derive"]
            require(len(edges) == 2, f"wrong number of {name} calls")
            for (pc, setup, raw, after), edge in zip(pair, edges, strict=True):
                require(bytes.fromhex(edge["bytes"]) == bytes(raw) and
                        bytes.fromhex(edge["continuation_bytes"]) == bytes(after), f"wrong {name} call")
                if name == "quic_copy":
                    require(row["image_sha256"] == COPY[isa] and copy + edge["offset"] == pc,
                            "wrong registered copy or address")
                else:
                    require(int(edge["site"], 16) == pc and int(edge["continuation"], 16) == pc + len(raw) and
                            bytes.fromhex(edge["setup_bytes"]).endswith(bytes(setup)) and
                            bytes.fromhex(edge["continuation_span"]).startswith(bytes(after)),
                            f"{name} caller disagrees with the registered window")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placement = measure(args.objdump, path, target, data, digest(wrapper), "InitialDerive",
                            sites, reg, setups=setups, nested=nested,
                            children=[(pool, bytes(literals)), *dep.values()])
        placement["crypto"] = {name: dict(entry=hex(pc), image_sha256=hashlib.sha256(raw).hexdigest())
                               for name, (pc, raw) in dep.items()}
        placements[target] = placement
    return placements

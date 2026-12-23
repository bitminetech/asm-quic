"""Check the unprotect instruction stream and both callers against all three callee registrations."""
import ast

from check_copy_linked import IMAGE_DIGEST as COPY

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "UnprotectMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicUnprotect{arch}Registered
open Quic.Unprotect.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.Unprotect.{arch}.registered{os}"
        profile = f"({instance}).profile"
        code += f'''
#eval IO.FS.writeBinFile "{target}.unprotect" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.unprotect-map" (reprStr (let m := linkMap {profile}
  (sites {profile}, m.entry.toNat, m.callers.map edge, m.calls.map edge,
   (Quic.HpCore.Registered.linkMap {profile}).entry.toNat,
   (Quic.HkdfExtract.Registered.linkMap {profile}).copyEntry.toNat,
   (maskEntry {profile}).toNat)))
'''
    src.write_text(code)
    job.run("lean", src)
    return job.out / f"linux-{isa}.unprotect", {
        k: ast.literal_eval((job.out / f"{k}.unprotect-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        wrapper = model.parent / f"{target}.unprotect"
        data = wrapper.read_bytes()
        sites, entry, callers, calls, hp, copy, mask = registrations[target]
        require(len(callers) == 2 and len(calls) == 3, "unexpected unprotect call count")
        nested = {}
        for (pc, setup, raw, after), dest in zip(calls, (copy, hp, mask), strict=True):
            off = pc - entry
            start, end = off - len(setup), off + len(raw)
            require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                    "misaligned call window")
            require(data[start:end + len(after)] == bytes(setup + raw + after), "call window differs")
            nested[pc] = dest
        require(len(nested) == 3, "duplicate call site")
        for name, dest, pair in (("quic_copy", copy, calls[:1]),
                                 ("quic_hp_mask", hp, calls[1:2]),
                                 ("quic_mask_header", mask, calls[2:])):
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == dest,
                    f"wrong {name} build or placement")
            edges = [c for c in row["placement"]["calls"] if c["caller"] == "quic_unprotect"]
            require(len(edges) == len(pair), f"wrong number of {name} calls")
            for (pc, setup, raw, after), edge in zip(pair, edges, strict=True):
                require(bytes.fromhex(edge["bytes"]) == bytes(raw) and
                        bytes.fromhex(edge["continuation_bytes"]) == bytes(after), f"wrong {name} call")
                if name == "quic_copy":
                    require(row["image_sha256"] == COPY[isa] and copy + edge["offset"] == pc,
                            "wrong registered copy or address")
                elif name == "quic_mask_header":
                    require(int(edge["site"], 16) == pc and int(edge["continuation"], 16) == pc + len(raw),
                            "wrong registered mask header address")
                else:
                    require(int(edge["site"], 16) == pc and int(edge["setup"], 16) == pc - len(setup) and
                            int(edge["continuation"], 16) == pc + len(raw) and
                            bytes.fromhex(edge["setup_bytes"]) == bytes(setup) and
                            bytes.fromhex(edge["continuation_span"]) == bytes(after),
                            f"{name} caller disagrees with the registered window")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(wrapper), "Unprotect",
                                     sites, reg, setups=setups, nested=nested)
    return placements

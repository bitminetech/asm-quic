"""Bind the decision, incoming timer call and both outgoing calls to the same runner."""
import ast

from check_timer_calls import check_callee
from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "MaybeKeyUpdateMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicMaybeKeyUpdate{arch}Registered
open Quic.MaybeKeyUpdate.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.MaybeKeyUpdate.{arch}.registered{os}"
        profile = f"({instance}).profile"
        code += f'''
#eval IO.FS.writeBinFile "{target}.maybekeyupdate" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.maybekeyupdate-map" (reprStr (let m := linkMap {profile}
  (sites {profile}, m.entry.toNat, m.callers.map edge, m.calls.map edge,
   (Quic.KeyUpdate.Registered.linkMap {profile}).entry.toNat, m.timer.toNat)))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.maybekeyupdate"
    for target in profiles:
        require(digest(job.out / f"{target}.maybekeyupdate") == digest(image), "maybe_key_update image differs")
    return image, {k: ast.literal_eval((job.out / f"{k}.maybekeyupdate-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, calls, update, timer = registrations[target]
        require(len(callers) == 1 and len(calls) == 2, "unexpected maybe_key_update call count")
        nested = {}
        children = [("quic_key_update", update), ("quic_phase_start", timer)]
        for (pc, setup, raw, after), (name, dest) in zip(calls, children, strict=True):
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == dest,
                    f"wrong {name} build or placement")
            edges = [c for c in row["placement"]["calls"] if c["caller"] == "quic_maybe_key_update"]
            require(len(edges) == 1, f"wrong number of {name} calls")
            off = pc - entry
            start, end = off - len(setup), off + len(raw)
            require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                    "misaligned call window")
            require(data[start:end + len(after)] == bytes(setup + raw + after), "call window differs")
            edge, = edges
            site = int(edge["site"], 16)
            require(site == pc and bytes.fromhex(edge["bytes"]) == bytes(raw) and
                    bytes.fromhex(edge["continuation_bytes"]) == bytes(after), f"wrong {name} call")
            require(int(edge["continuation"], 16) == entry + end, f"wrong {name} return address")
            if name == "quic_key_update":
                require(bytes.fromhex(edge["setup_bytes"]).endswith(bytes(setup)) and
                        bytes.fromhex(edge["continuation_span"]).startswith(bytes(after)),
                        "key update window differs from its registered caller")
            else:
                pto = [r for r in records if r["function"] == "quic_pto_period" and
                       r["isa"] == isa and r["os"] == system]
                require(len(pto) == 1, "missing unique quic_pto_period registration")
                check_callee(row, pto[0])
            nested[pc] = dest
        require(len(nested) == 2, "duplicate call site")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "MaybeKeyUpdate",
                                     sites, reg, setups=setups, nested=nested)
    return placements

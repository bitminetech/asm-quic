"""Check the TLS dispatcher, Finished MAC and equality call windows."""
import ast

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "OnFinMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicOnFin{arch}Registered
open Quic.OnFin.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.OnFin.{arch}.registered{os}"
        profile = f"({instance}).profile"
        code += f'''
#eval IO.FS.writeBinFile "{target}.on-fin" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.on-fin-map" (reprStr (let m := linkMap {profile}
  (sites {profile}, m.entry.toNat, m.callers.map edge, m.calls.map edge, m.equalEntry.toNat,
   (Quic.FinishedMac.Registered.linkMap {profile}).entry.toNat)))
'''
    src.write_text(code)
    job.run("lean", src)
    return job.out / f"linux-{isa}.on-fin", {
        k: ast.literal_eval((job.out / f"{k}.on-fin-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        data = model.read_bytes()
        sites, entry, callers, calls, equal, mac = registrations[target]
        require(len(callers) == 1 and len(calls) == 2, "unexpected Finished call roster")
        nested = {}
        for name, dest, (pc, setup, raw, after) in zip(("quic_finished_mac", "quic_equal"),
                                                      (mac, equal), calls, strict=True):
            off = pc - entry
            start, end = off - len(setup), off + len(raw)
            require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                    "misaligned call window")
            require(data[start:end + len(after)] == bytes(setup + raw + after), "call window differs")
            rows = [r for r in records if r["function"] == name and
                    r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == dest,
                    f"wrong {name} build or placement")
            edges = [c for c in row["placement"]["calls"] if c["caller"] == "quic_on_fin"]
            require(len(edges) == 1, f"missing unique call to {name}")
            edge, = edges
            if name == "quic_equal":
                require(dest + edge["offset"] == pc and edge["call"] == raw and
                        edge["first"] + edge["second"] == after and end + len(edge["first"]) in sites,
                        "equality caller disagrees with registered window")
            else:
                require(int(edge["site"], 16) == pc and int(edge["continuation"], 16) == entry + end and
                        bytes.fromhex(edge["bytes"]) == bytes(raw) and
                        bytes.fromhex(edge["setup_bytes"]).endswith(bytes(setup)) and
                        bytes.fromhex(edge["continuation_span"]).startswith(bytes(after)),
                        "Finished MAC caller disagrees with registered window")
            require(pc not in nested, "duplicate call")
            nested[pc] = dest
        reg = [(entry, site, op, ret) for site, _, op, ret in callers]
        setups = {site: bytes(head) for site, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "OnFin",
                                     sites, reg, setups=setups, nested=nested)
    return placements

"""Check both Finished message callers and the linked Finished MAC call."""
import ast

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "FinMessageMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicFinMessage{arch}Registered
open Quic.FinMessage.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.FinMessage.{arch}.registered{os}"
        profile = f"({instance}).profile"
        code += f'''
#eval IO.FS.writeBinFile "{target}.fin-message" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.fin-message-map" (reprStr (let m := linkMap {profile}
  (sites {profile}, m.entry.toNat, m.callers.map edge, edge m.call,
   (Quic.FinishedMac.Registered.linkMap {profile}).entry.toNat)))
'''
    src.write_text(code)
    job.run("lean", src)
    return job.out / f"linux-{isa}.fin-message", {
        k: ast.literal_eval((job.out / f"{k}.fin-message-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        data = model.read_bytes()
        sites, entry, callers, (pc, setup, raw, after), dest = registrations[target]
        require(len(callers) == 2, "expected both Finished message callers")
        off = pc - entry
        start, end = off - len(setup), off + len(raw)
        require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                "misaligned call window")
        require(data[start:end + len(after)] == bytes(setup + raw + after), "call window differs")
        rows = [r for r in records if r["function"] == "quic_finished_mac" and
                r["isa"] == isa and r["os"] == system]
        require(len(rows) == 1, "missing unique quic_finished_mac registration")
        row, = rows
        require(row["proof"] == "equal" and row["source_commit"] == args.source and
                row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == dest,
                "wrong quic_finished_mac build or placement")
        edges = [c for c in row["placement"]["calls"] if c["caller"] == "quic_fin_message"]
        require(len(edges) == 1, "missing unique call to quic_finished_mac")
        edge, = edges
        require(int(edge["site"], 16) == pc and int(edge["continuation"], 16) == entry + end and
                bytes.fromhex(edge["bytes"]) == bytes(raw) and
                bytes.fromhex(edge["setup_bytes"]).endswith(bytes(setup)) and
                bytes.fromhex(edge["continuation_span"]).startswith(bytes(after)),
                "quic_finished_mac caller disagrees with registered window")
        reg = [(entry, site, op, ret) for site, _, op, ret in callers]
        setups = {site: bytes(head) for site, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "FinMessage",
                                     sites, reg, setups=setups, nested={pc: dest})
    return placements

"""Bind both installation callers and both packet key calls to their target records."""
import ast

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "InstallKeysMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicInstallKeys{arch}Registered
open Quic.InstallKeys.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.InstallKeys.{arch}.registered{os}"
        profile = f"({instance}).profile"
        code += f'''
#eval IO.FS.writeBinFile "{target}.install" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.install-map" (reprStr (let m := linkMap {profile}
  (sites {profile}, m.entry.toNat, m.callers.map edge, m.calls.map edge,
   (Quic.DeriveKeys.Registered.linkMap {profile}).entry.toNat)))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.install"
    for target in profiles:
        require(digest(job.out / f"{target}.install") == digest(image), "install_keys image differs")
    return image, {k: ast.literal_eval((job.out / f"{k}.install-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, calls, dest = registrations[target]
        require(len(callers) == 2 and len(calls) == 2, "unexpected install_keys call count")
        name = "quic_derive_keys"
        rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
        require(len(rows) == 1, f"missing unique {name} registration")
        row, = rows
        require(row["proof"] == "equal" and row["source_commit"] == args.source and
                row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == dest,
                f"wrong {name} build or placement")
        edges = [c for c in row["placement"]["calls"] if c["caller"] == "quic_install_keys"]
        require(len(edges) == 2, "wrong number of registered key calls")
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
        require(len(nested) == 2, "duplicate call site")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "InstallKeys",
                                     sites, reg, setups=setups, nested=nested)
    return placements

"""Bind both traffic labels and all four calls in the application key schedule."""
import ast

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "AppKeysMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicAppKeys{arch}Registered
open Quic.AppKeys.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.AppKeys.{arch}.registered{os}"
        profile = f"({instance}).profile"
        code += f'''
#eval IO.FS.writeBinFile "{target}.appkeys" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.appkeys-map" (reprStr (let m := linkMap {profile}
  (sites {profile}, m.entry.toNat, m.callers.map edge, m.calls.map edge,
   (Quic.DeriveSecret.Registered.linkMap {profile}).entry.toNat,
   (Quic.InstallKeys.Registered.linkMap {profile}).entry.toNat,
   (Quic.NextRxKeys.Registered.linkMap {profile}).entry.toNat, m.literal.toNat,
   (Quic.AppKeys.Side.client.label ++ Quic.AppKeys.Side.server.label).map UInt8.toNat)))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.appkeys"
    for target in profiles:
        require(digest(job.out / f"{target}.appkeys") == digest(image), "app_keys image differs")
    return image, {k: ast.literal_eval((job.out / f"{k}.appkeys-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, calls, secret, install, update, literal, label = registrations[target]
        require(len(callers) == 2 and len(calls) == 4, "unexpected app_keys call count")
        require(bytes(label) == b"c ap traffics ap traffic", "wrong application traffic labels")
        require(literal == entry + {"x86_64": 18312, "arm64": 17560, "riscv64": 14200}[isa],
                "wrong application traffic labels address")
        nested = {}
        children = [("quic_derive_secret", secret), ("quic_derive_secret", secret),
                    ("quic_install_keys", install), ("quic_next_rx_keys", update)]
        for (pc, setup, raw, after), (name, dest) in zip(calls, children, strict=True):
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == dest,
                    f"wrong {name} build or placement")
            edges = [c for c in row["placement"]["calls"] if c["caller"] == "quic_app_keys"]
            require(len(edges) == (2 if name == "quic_derive_secret" else 1), f"wrong number of {name} calls")
            edge, = (c for c in edges if int(c['site'], 16) == pc)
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
        require(len(nested) == 4, "duplicate call site")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "AppKeys",
                                     sites, reg, setups=setups, nested=nested,
                                     children=[(literal, bytes(label))])
    return placements

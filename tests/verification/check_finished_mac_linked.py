"""Bind both Finished callers, the label, three QUIC callees and the direct HMAC invocation."""
import ast

import check_hkdf_dependency as hkdf
from check_copy_linked import IMAGE_DIGEST as COPY
from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    hkdf.extract(job, isa)
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "FinishedMacMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicFinishedMac{arch}Registered
open Quic.FinishedMac.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.FinishedMac.{arch}.registered{os}"
        profile = f"({instance}).profile"
        code += f'''
#eval IO.FS.writeBinFile "{target}.finished" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.finished-map" (reprStr (let m := linkMap {profile}
  let e := Quic.ExpandLabel.Registered.linkMap {profile}
  (sites {profile}, m.entry.toNat, m.callers.map edge, m.calls.map edge, m.literal.toNat,
   Quic.FinishedMac.label.map UInt8.toNat, e.entry.toNat,
   (Quic.TlsHash.Registered.linked {profile}).entry.toNat, e.copyEntry.toNat, e.hmacEntry.toNat)))
'''
    src.write_text(code)
    job.run("lean", src)
    return job.out / f"linux-{isa}.finished", {
        k: ast.literal_eval((job.out / f"{k}.finished-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    table = hkdf.read(model.parent / "hkdf.dep", args.isa)
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        wrapper = model.parent / f"{target}.finished"
        data = wrapper.read_bytes()
        sites, entry, callers, calls, literal, label, *targets = registrations[target]
        require(len(callers) == 2 and len(calls) == 4, "unexpected Finished call count")
        require(bytes(label) == b"finished", "wrong Finished label")
        distance = {"x86_64": 18807, "arm64": 18087, "riscv64": 14647}[isa]
        require(literal == entry + distance, "wrong Finished label address")
        dep = hkdf.check(args.objdump, path, target, table)
        children = list(dep.values()) + [(literal, bytes(label))]
        nested = {}
        names = ("quic_expand_label", "quic_tls_hash", "quic_copy", "crypto_hmac_sha256")
        for name, dest, (pc, setup, raw, after) in zip(names, targets, calls, strict=True):
            off = pc - entry
            start, end = off - len(setup), off + len(raw)
            require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                    "misaligned call window")
            require(data[start:end + len(after)] == bytes(setup + raw + after), "call window differs")
            nested[pc] = dest
            if name == "crypto_hmac_sha256":
                require(dest == dep[name][0], "wrong HMAC entry")
                continue
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == dest,
                    f"wrong {name} build or placement")
            edges = [c for c in row["placement"]["calls"] if c["caller"] == "quic_finished_mac"]
            require(len(edges) == 1, f"missing unique call to {name}")
            edge, = edges
            require(bytes.fromhex(edge["bytes"]) == bytes(raw) and
                    bytes.fromhex(edge["continuation_bytes"]) == bytes(after), f"wrong {name} call")
            if name == "quic_copy":
                require(row["image_sha256"] == COPY[isa] and dest + edge["offset"] == pc,
                        "wrong copy image or site")
            else:
                require(int(edge["site"], 16) == pc and int(edge["continuation"], 16) == entry + end and
                        bytes.fromhex(edge["setup_bytes"]).endswith(bytes(setup)) and
                        bytes.fromhex(edge["continuation_span"]).startswith(bytes(after)),
                        f"{name} caller disagrees with the registered window")
        require(len(nested) == 4, "duplicate call site")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(wrapper), "FinishedMac",
                                     sites, reg, setups=setups, nested=nested, children=children)
    return placements

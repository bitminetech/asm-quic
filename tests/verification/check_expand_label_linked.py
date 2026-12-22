"""Check ten Expand-Label callers, the staging and output copies, and linked HKDF-Expand."""
import ast
import hashlib

import check_hkdf_dependency as hkdf
from check_copy_linked import IMAGE_DIGEST as COPY
from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    hkdf.extract(job, isa)
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "ExpandLabelMap.lean"
    leaf = "imageBytes.map UInt8.ofBitVec" if isa == "riscv64" else "image"
    helper = "Expected.QuicCopyARM64Baseline" if isa == "arm64" else f"Models.QuicCopy{arch}"
    code = f"""import {helper}
import Expected.QuicExpandLabel{arch}Registered
open Quic.ExpandLabel.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
#eval IO.FS.writeBinFile "hkdf.copy" ⟨(Quic.Copy.{arch}.{leaf}).toArray⟩
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.ExpandLabel.{arch}.registered{os}"
        code += f'''
#eval IO.FS.writeBinFile "{target}.wrapper" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.labelmap" (reprStr (let m := linkMap ({instance}).profile
  (sites ({instance}).profile, m.entry.toNat, m.callers.map edge, m.copyEntry.toNat, m.hmacEntry.toNat,
   m.expandEntry.toNat, m.copies.map edge, edge m.expand)))
'''
    src.write_text(code)
    job.run("lean", src)
    return job.out / f"linux-{isa}.wrapper", {
        k: ast.literal_eval((job.out / f"{k}.labelmap").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    table = hkdf.read(model.parent / "hkdf.dep", args.isa)
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        wrapper = model.parent / f"{target}.wrapper"
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, copy, hmac, expand_pc, copies, *expand = registrations[target]
        require(len(callers) == 10 and len(copies) == (4 if isa == "riscv64" else 3), "wrong Expand call roster")
        data = wrapper.read_bytes()
        dep = hkdf.check(args.objdump, path, target, table)
        require(hmac == dep["crypto_hmac_sha256"][0] and expand_pc == dep["crypto_hkdf_expand"][0],
                "wrong linked HMAC or Expand entry")
        children = list(dep.values())
        outgoing = {}

        def window(edge, callee):
            site, head, raw, after = edge
            first = site - entry - len(head)
            last = site - entry + len(raw)
            require(head and after and all(i in sites for i in (first, site-entry, last, last+len(after))),
                    "unaligned Expand call window")
            require(data[first:last+len(after)] == bytes(head + raw + after), "wrong Expand call window")
            outgoing[site] = callee
            return dict(entry=hex(callee), site=hex(site), setup=bytes(head).hex(),
                        call=bytes(raw).hex(), resume=bytes(after).hex())

        code = (model.parent / "hkdf.copy").read_bytes()
        padding = b"\x01\0" if isa == "riscv64" else b""
        size = len(code) - len(padding)
        require(code[size:] == padding and hashlib.sha256(code[:size]).hexdigest() == COPY[isa],
                "unexpected copy fetch image")
        matches = [r for r in records if r["function"] == "quic_copy" and
                   r["isa"] == isa and r["os"] == system]
        require(len(matches) == 1, "missing unique quic_copy proof")
        prior, = matches
        require(prior["proof"] == "equal" and prior["source_commit"] == args.source and
                prior["artifact_sha256"] == info["sha256"] and int(prior["linked_entry"], 16) == copy
                and prior["image_sha256"] == COPY[isa], "quic_copy build or address differs")
        edges = [e for e in prior["placement"]["calls"] if e["caller"] == "quic_expand_label"]
        require(len(edges) == len(copies), "incomplete copy records")
        nested = dict(copy=[], expand=window(expand, expand_pc))
        for edge, span in zip(edges, copies, strict=True):
            item = window(span, copy)
            require(copy + edge["offset"] == span[0] and edge["bytes"] == item["call"] and
                    edge["continuation_bytes"] == item["resume"], "wrong quic_copy return or call")
            nested["copy"].append(dict(item, image_sha256=COPY[isa], fetch_padding=padding.hex()))
        children.append((copy, code))
        require(len(outgoing) == 1 + len(copies), "overlapping Expand call sites")
        reg = [(entry, site, op, after) for site, _, op, after in callers]
        setups = {site: bytes(head) for site, head, _, _ in callers}
        row = measure(args.objdump, path, target, data, digest(wrapper), "ExpandLabel",
                      sites, reg, setups=setups, nested=outgoing, children=children)
        row["nested"] = nested
        row["crypto"] = {name: dict(entry=hex(pc), image_sha256=hashlib.sha256(raw).hexdigest())
                         for name, (pc, raw) in dep.items()}
        placements[target] = row
    return placements

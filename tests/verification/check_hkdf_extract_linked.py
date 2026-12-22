"""Bind the two handshake calls, staging helpers and the scalar Extract dependency."""
import ast
import hashlib

import check_hkdf_dependency as hkdf
from check_copy_linked import IMAGE_DIGEST as COPY
from check_registered_leaves import PROFILES, measure
from check_zero_linked import IMAGE_DIGEST as ZERO
from ci_modules import digest, require


def extract(job, isa):
    hkdf.extract(job, isa)
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "HkdfExtractMap.lean"
    leaf = "imageBytes.map UInt8.ofBitVec" if isa == "riscv64" else "image"
    imports = (f"import Expected.Quic{n}ARM64Baseline" if isa == "arm64" else
               f"import Models.Quic{n}{arch}" for n in ("Zero", "Copy"))
    code = "\n".join(imports) + f"""
import Expected.QuicHkdfExtract{arch}Registered
open Quic.HkdfExtract.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
#eval IO.FS.writeBinFile "hkdf.zero" ⟨(Quic.Zero.{arch}.{leaf}).toArray⟩
#eval IO.FS.writeBinFile "hkdf.copy" ⟨(Quic.Copy.{arch}.{leaf}).toArray⟩
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.HkdfExtract.{arch}.registered{os}"
        code += f'''
#eval IO.FS.writeBinFile "{target}.wrapper" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.extractmap" (reprStr (let m := linkMap ({instance}).profile
  (sites ({instance}).profile, m.entry.toNat, [edge m.handshake, edge m.master],
   m.zeroEntry.toNat, m.copyEntry.toNat, m.hmacEntry.toNat, m.extractEntry.toNat,
   [edge m.zeroSalt, edge m.zeroIkm, edge m.copySalt, edge m.copyIkm, edge m.extract])))
'''
    src.write_text(code)
    job.run("lean", src)
    return job.out / f"linux-{isa}.wrapper", {
        k: ast.literal_eval((job.out / f"{k}.extractmap").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    table = hkdf.read(model.parent / "hkdf.dep", args.isa)
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        wrapper = model.parent / f"{target}.wrapper"
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, zero, copy, hmac, extract_pc, calls = registrations[target]
        require(len(callers) == 2 and len(calls) == 5, "wrong Extract call roster")
        data = wrapper.read_bytes()
        dep = hkdf.check(args.objdump, path, target, table)
        require(hmac == dep["crypto_hmac_sha256"][0] and extract_pc == dep["crypto_hkdf_extract"][0],
                "wrong linked HMAC or Extract entry")
        children = list(dep.values())
        outgoing = {}

        def window(edge, callee):
            site, head, raw, after = edge
            first = site - entry - len(head)
            last = site - entry + len(raw)
            require(head and after and all(i in sites for i in (first, site-entry, last, last+len(after))),
                    "unaligned Extract call window")
            require(data[first:last+len(after)] == bytes(head + raw + after), "wrong Extract call window")
            outgoing[site] = callee
            return dict(entry=hex(callee), site=hex(site), setup=bytes(head).hex(),
                        call=bytes(raw).hex(), resume=bytes(after).hex())

        nested = {}
        for name, location, pin, pair in (("zero", zero, ZERO, calls[:2]), ("copy", copy, COPY, calls[2:4])):
            code = (model.parent / f"hkdf.{name}").read_bytes()
            padding = b"\x01\0" if isa == "riscv64" else b""
            size = len(code) - len(padding)
            require(code[size:] == padding and hashlib.sha256(code[:size]).hexdigest() == pin[isa],
                    f"unexpected {name} fetch image")
            matches = [r for r in records if r["function"] == f"quic_{name}" and
                       r["isa"] == isa and r["os"] == system]
            require(len(matches) == 1, f"missing unique quic_{name} proof")
            prior, = matches
            require(prior["proof"] == "equal" and prior["source_commit"] == args.source and
                    prior["artifact_sha256"] == info["sha256"] and int(prior["linked_entry"], 16) == location
                    and prior["image_sha256"] == pin[isa], f"quic_{name} build or address differs")
            edges = [e for e in prior["placement"]["calls"] if e["caller"] == "quic_hkdf_extract"]
            require(len(edges) == 2, f"expected both {name} calls")
            nested[name] = []
            for edge, span in zip(edges, pair, strict=True):
                item = window(span, location)
                require(location + edge["offset"] == span[0] and edge["bytes"] == item["call"] and
                        edge["continuation_bytes"] == item["resume"], f"wrong quic_{name} return or call")
                nested[name].append(dict(item, image_sha256=pin[isa], fetch_padding=padding.hex()))
            children.append((location, code))
        nested["extract"] = window(calls[4], extract_pc)
        require(len(outgoing) == 5, "overlapping Extract call sites")
        reg = [(entry, site, op, after) for site, _, op, after in callers]
        setups = {site: bytes(head) for site, head, _, _ in callers}
        row = measure(args.objdump, path, target, data, digest(wrapper), "HkdfExtract",
                      sites, reg, setups=setups, nested=outgoing, children=children)
        row["nested"] = nested
        row["crypto"] = {name: dict(entry=hex(pc), image_sha256=hashlib.sha256(raw).hexdigest())
                         for name, (pc, raw) in dep.items()}
        placements[target] = row
    return placements

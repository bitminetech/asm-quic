"""Bind VN to its caller, reservation, three copies, random draw and SHA-256."""
import ast
import hashlib
import subprocess

from check_registered_leaves import LABEL, PROFILES, measure, ranges
from check_copy_linked import IMAGE_DIGEST
from ci_modules import digest, require


def extract(job, isa):
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "SendVNMap.lean"
    code = f"""import Expected.QuicSendVN{arch}Registered
open Quic.SendVN.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target, profile in profiles.items():
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.SendVN.{arch}.registered{os}"
        code += f'''
#eval IO.FS.writeBinFile "{target}.wrapper" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeBinFile "{target}.copy" ⟨({instance}).copy.toArray⟩
#eval IO.FS.writeBinFile "{target}.sha" ⟨({instance}).sha.toArray⟩
#eval IO.FS.writeBinFile "{target}.action" ⟨({instance}).actionCode.toArray⟩
#eval IO.FS.writeBinFile "{target}.random" ⟨(Quic.Random.Registered.fetchImage .{profile}).toArray⟩
#eval IO.FS.writeFile "{target}.send_vnmap" (reprStr (let m := linkMap .{profile}
  (sites .{profile}, m.entry.toNat, (child .{profile}).toNat, [edge m.incoming],
   m.actionEntry.toNat, m.copyEntry.toNat, m.randomEntry.toNat,
   [edge m.action, edge m.route, edge m.random, edge m.source, edge m.destination])))
'''
    src.write_text(code)
    job.run("lean", src)
    return job.out / f"linux-{isa}.wrapper", {
        k: ast.literal_eval((job.out / f"{k}.send_vnmap").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    pins = {
        "arm64": "8c341cfdb8ad9f28a3c84008c8993ba79f1059ac316539aee04885fcbb174744",
        "x86_64": "b022387787ecadcf7a4b1bdd10decabaa2cabff7ccfa158e2b24d5f1775a3a31",
        "riscv64": "fedb577802d60a6a606fff69f6c51e418af8dcd7b35f114f3712f3601bde19d8",
    }
    placements = {}
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        wrapper = model.parent / f"{target}.wrapper"
        sha = model.parent / f"{target}.sha"
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        require(digest(sha) == pins[isa], "unreviewed SHA-256 model")
        sites, entry, child, callers, action, copy_entry, random, calls = registrations[target]
        require(len(callers) == 1 and len(calls) == 5, "unexpected VN call roster")
        data = wrapper.read_bytes()
        symbol = "_crypto_sha256" if system == "macos" else "crypto_sha256"
        labels = [int(m[1], 16) for line in subprocess.check_output([args.objdump, "-d", path],
                  text=True).splitlines() if (m := LABEL.fullmatch(line)) and m[2] == symbol]
        require(labels == [child], "wrong or ambiguous crypto_sha256 symbol")
        code_size = {"arm64": 604, "x86_64": 0x385, "riscv64": 0x416}[isa]
        ranges(args.objdump, path, target, sha.read_bytes()[:code_size], child, symbol=symbol)
        copy = (model.parent / f"{target}.copy").read_bytes()
        padding = b"\x01\0" if isa == "riscv64" else b""
        size = len(copy) - len(padding)
        require(copy[size:] == padding and hashlib.sha256(copy[:size]).hexdigest() == IMAGE_DIGEST[isa],
                "unexpected copy fetch image")

        def checked(name, address):
            matches = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(matches) == 1, f"missing unique {name} proof")
            prior, = matches
            require(prior["proof"] == "equal" and prior["source_commit"] == args.source and
                    prior["artifact_sha256"] == info["sha256"] and int(prior["linked_entry"], 16) == address,
                    f"{name} build or address differs")
            return prior

        def window(edge):
            site, head, raw, after = edge
            first = site - entry - len(head)
            last = site - entry + len(raw)
            require(head and after and all(i in sites for i in (first, site-entry, last, last+len(after))),
                    "unaligned call window")
            require(data[first:last+len(after)] == bytes(head + raw + after), "wrong VN call window")
            return site, head, raw, after

        copy_sites = [calls[i] for i in (1, 3, 4)]
        prior = checked("quic_copy", copy_entry)
        edges = [e for e in prior["placement"]["calls"] if e["caller"] == "quic_send_vn"]
        require(len(edges) == len(copy_sites) == 3, "expected all three copies")
        outgoing = {}
        copies = []
        for edge, call_site in zip(edges, copy_sites):
            site, head, raw, after = window(call_site)
            require(copy_entry + edge["offset"] == site and bytes.fromhex(edge["bytes"]) == bytes(raw) and
                    bytes.fromhex(edge["continuation_bytes"]) == bytes(after), "wrong quic_copy call")
            outgoing[site] = copy_entry
            copies.append(dict(entry=hex(copy_entry), site=hex(site), setup=bytes(head).hex(),
                               call=bytes(raw).hex(), resume=bytes(after).hex(),
                               image_sha256=IMAGE_DIGEST[isa], fetch_padding=padding.hex()))
        children = [(child, sha.read_bytes()), (copy_entry, copy)]
        nested = {}
        for name, location, index in (("quic_action", action, 0), ("quic_random", random, 2)):
            prior = checked(name, location)
            code = model.parent / f"{target}.{name.removeprefix('quic_')}"
            require(digest(code) == prior["image_sha256"], f"{name} fetch image differs")
            edges = [e for e in prior["placement"]["calls"] if e["caller"] == "quic_send_vn"]
            require(len(edges) == 1, f"wrong VN call count for {name}")
            edge, = edges
            site, head, raw, after = window(calls[index])
            require(int(edge["site"], 16) == site and bytes.fromhex(edge["bytes"]) == bytes(raw)
                    and int(edge["continuation"], 16) == site + len(raw)
                    and bytes(after).startswith(bytes.fromhex(edge["continuation_bytes"])),
                    f"wrong VN call or return to {name}")
            first = int(edge["setup"], 16) - entry
            require(first in sites and first < site - entry and
                    data[first:site-entry] == bytes.fromhex(edge["setup_bytes"]), f"wrong {name} setup")
            if name == "quic_random":
                hash_call = prior["placement"]["sha256_call"]
                require(int(hash_call["entry"], 16) == child and hash_call["image_sha256"] == digest(sha),
                        "wrong random SHA-256 dependency")
                require(int(prior["placement"]["copy_call"]["entry"], 16) == copy_entry,
                        "wrong random copy dependency")
            children.append((location, code.read_bytes()))
            outgoing[site] = location
            nested[name] = dict(entry=hex(location), site=hex(site), setup=bytes(head).hex(),
                                call=bytes(raw).hex(), resume=bytes(after).hex(), image_sha256=digest(code))
        require(len(outgoing) == 5, "overlapping VN call sites")
        reg = [(entry, site, op, after) for site, _, op, after in callers]
        setups = {site: bytes(head) for site, head, _, _ in callers}
        row = measure(args.objdump, path, target, data, digest(wrapper), "SendVN",
                      sites, reg, setups=setups, nested=outgoing, children=children)
        row["copy_calls"] = copies
        row["nested"] = nested
        row["sha256_call"] = hash_call
        placements[target] = row
    return placements

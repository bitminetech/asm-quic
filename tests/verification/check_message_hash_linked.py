"""Bind both TLS dispatcher calls and both direct sites in message_hash."""
import ast

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "MessageHashMap.lean"
    code = """import Expected.QuicMessageHashLinked
open Quic.MessageHash.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target, profile in profiles.items():
        code += f'''
#eval IO.FS.writeBinFile "{target}.message" ⟨(fetchImage .{profile}).toArray⟩
#eval IO.FS.writeFile "{target}.message-map" (reprStr (let m := linkMap .{profile}
  (sites .{profile}, m.entry.toNat, m.incoming.map edge,
   [( (Quic.TlsHash.Registered.linked .{profile}).entry.toNat, edge m.hash),
    (m.copyEntry.toNat, edge m.copySite)])))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.message"
    for target in profiles:
        require(digest(job.out / f"{target}.message") == digest(image), "message_hash image differs")
    return image, {k: ast.literal_eval((job.out / f"{k}.message-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, children = registrations[target]
        require(len(callers) == len(children) == 2, "unexpected message_hash call count")
        nested = {}
        for name, child in zip(("quic_tls_hash", "quic_copy"), children):
            dest, pc, setup, raw, after = child
            off = pc - entry
            start, end = off - len(setup), off + len(raw)
            require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                    "misaligned call window")
            require(data[start:end + len(after)] == bytes(setup + raw + after), "call window differs")
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == dest,
                    f"wrong {name} build or placement")
            edges = [c for c in row["placement"]["calls"] if c["caller"] == "quic_message_hash"]
            require(len(edges) == 1, f"missing unique call to {name}")
            edge, = edges
            site = dest + edge["offset"] if name == "quic_copy" else int(edge["site"], 16)
            require(site == pc and bytes.fromhex(edge["bytes"]) == bytes(raw) and
                    bytes.fromhex(edge["continuation_bytes"]) == bytes(after), f"wrong {name} call")
            if name == "quic_tls_hash":
                require(int(edge["continuation"], 16) == entry + end and
                        bytes.fromhex(edge["setup_bytes"]).endswith(bytes(setup)) and
                        bytes.fromhex(edge["continuation_span"]).startswith(bytes(after)),
                        "TLS hash caller disagrees with the registered window")
            nested[pc] = dest
        require(len(nested) == 2, "duplicate call site")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "MessageHash",
                                     sites, reg, setups=setups, nested=nested)
    return placements

"""Check the reader's linked sites and match them to the three callee registrations."""
import ast

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "ReaderMap.lean"
    code = """import Expected.QuicTPReadLinked
open Quic.TPRead.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
def kind : Callee → String
  | .varint => "quic_vget"
  | .cid => "quic_cid_is"
  | .copy => "quic_copy"
"""
    for target, profile in profiles.items():
        code += f'''
#eval IO.FS.writeBinFile "{target}.reader" ⟨(fetchImage .{profile}).toArray⟩
#eval IO.FS.writeFile "{target}.map" (reprStr (let m := linkMap .{profile}
  (sites .{profile}, m.entry.toNat, m.incoming.map edge,
    m.nested.map fun c => (kind c.kind, c.entry.toNat, edge c.edge))))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.reader"
    for target in profiles:
        require(digest(job.out / f"{target}.reader") == digest(image), "reader differs across OS builds")
    return image, {k: ast.literal_eval((job.out / f"{k}.map").read_text()) for k in profiles}


def child_calls(record):
    name = record["function"]
    dest = int(record["linked_entry"], 16)
    for edge in record["placement"]["calls"]:
        if edge["caller"].removeprefix("_") != "quic_tp_read":
            continue
        pc = dest + edge["offset"] if name == "quic_copy" else int(edge["site"], 16)
        raw = bytes.fromhex(edge["bytes"])
        if name == "quic_cid_is":
            end = int(edge["resume"], 16)
            after = bytes.fromhex(edge["continuation"])
        else:
            end = pc + len(raw) if name == "quic_copy" else int(edge["continuation"], 16)
            after = bytes.fromhex(edge["continuation_bytes"])
        require(pc + len(raw) == end, f"return PC differs for {name}")
        yield pc, (name, dest, raw, after)


def check(args, manifest, model, registrations, records):
    isa = args.isa
    roster = ["quic_vget"] * 3 + ["quic_cid_is"]
    if isa != "arm64":
        roster.append("quic_copy")
    roster.extend(["quic_cid_is"] * 2)
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system = target.split("-")[0]
        path = args.artifact_root / info["path"]
        require(digest(path) == info["sha256"], "changed runner")
        sites, entry, callers, children = registrations[target]
        require([e[0] for e in children] == roster, "unexpected transport parameter reader calls")
        actual = {}
        for name in set(roster):
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"], f"wrong {name} build")
            for pc, edge in child_calls(row):
                require(pc not in actual, "duplicate registered child site")
                actual[pc] = edge
        nested = {}
        for name, dest, pc, setup, raw, after in children:
            off = pc - entry
            start, end = off - len(setup), off + len(raw)
            require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                    "misaligned call window")
            require(data[start:end + len(after)] == bytes(setup + raw + after), "call window differs")
            require(pc in actual, f"unbound call to {name}")
            fn, location, op, resume = actual.pop(pc)
            size = len(after) if name == "quic_cid_is" else sites[sites.index(end) + 1] - end
            require((fn, location, op) == (name, dest, bytes(raw)) and resume and
                    bytes(after[:size]) == resume, f"child disagrees on {name} call")
            nested[pc] = dest
        require(not actual and len(nested) == len(roster), "unmatched child calls")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "TPRead",
                                     sites, reg, setups=setups, nested=nested)
    return placements

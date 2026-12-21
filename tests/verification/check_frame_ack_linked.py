"""Check the ACK parser's caller and all direct child registrations."""
import ast

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "FrameAckMap.lean"
    code = """import Expected.QuicFrameAckLinked
open Quic.FrameAck.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
def kind : Callee → String
  | .triple => "quic_v3"
  | .space => "quic_space"
  | .single => "quic_vget"
  | .pair => "quic_v2"
  | .recovery => "quic_on_ack"
"""
    for target, profile in profiles.items():
        code += f'''
#eval IO.FS.writeBinFile "{target}.frameack" ⟨(fetchImage .{profile}).toArray⟩
#eval IO.FS.writeFile "{target}.map" (reprStr (let m := linkMap .{profile}
  (sites .{profile}, m.entry.toNat, m.incoming.map edge,
    m.nested.map fun c => (kind c.kind, c.entry.toNat, edge c.edge))))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.frameack"
    for target in profiles:
        require(digest(job.out / f"{target}.frameack") == digest(image), "FrameAck image differs across OS builds")
    return image, {k: ast.literal_eval((job.out / f"{k}.map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    roster = ["quic_v3", "quic_space", "quic_vget", "quic_v2", "quic_v3", "quic_on_ack"]
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, children = registrations[target]
        require(len(callers) == 1, "unexpected FrameAck callers")
        require([e[0] for e in children] == roster, "unexpected FrameAck calls")
        actual = {}
        for name in set(roster):
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"], f"wrong {name} build")
            location = row["linked_entry"] if name == "quic_space" else int(row["linked_entry"], 16)
            for edge in row["placement"]["calls"]:
                if edge["caller"] == "quic_frame_ack":
                    pc = (location + edge["offset"] if name == "quic_space"
                          else int(edge["site"], 16))
                    require(pc not in actual, "duplicate registered child site")
                    actual[pc] = (name, location, edge)
        nested = {}
        for name, dest, pc, setup, raw, after in children:
            off = pc - entry
            start, end = off - len(setup), off + len(raw)
            require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                    "misaligned call window")
            span = bytes(setup + raw + after)
            require(data[start:end + len(after)] == span, "call window differs")
            require(pc in actual, f"unbound call to {name}")
            fn, location, edge = actual.pop(pc)
            resume = edge["continuation"] if name == "quic_space" else edge["continuation_bytes"]
            if name == "quic_on_ack":
                resume = edge["continuation_span"]
            require((fn, location) == (name, dest) and bytes.fromhex(edge["bytes"]) == bytes(raw)
                    and bytes.fromhex(resume) == bytes(after), f"child disagrees on {name} call")
            if name != "quic_space":
                require(int(edge["continuation"], 16) == entry + end, f"wrong {name} return PC")
            if name in ("quic_v2", "quic_v3", "quic_on_ack"):
                require(int(edge["setup"], 16) == entry + start and
                        bytes.fromhex(edge["setup_bytes"]) == bytes(setup), f"wrong {name} arguments")
            nested[pc] = dest
        require(not actual and len(nested) == len(roster), "unmatched child calls")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "FrameAck",
                                     sites, reg, setups=setups, nested=nested)
    return placements

"""Check the connection notifier's caller and all direct child registrations."""
import ast

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "ConnTellMap.lean"
    code = """import Expected.QuicConnTellLinked
open Quic.ConnTell.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
def kind : Callee → String
  | .room => "quic_room"
  | .action => "quic_action"
  | .streamAt => "quic_stream_at"
  | .streamTell => "quic_stream_tell"
  | .connHandle => "quic_conn_handle"
  | .copy => "quic_copy"
"""
    for target, profile in profiles.items():
        code += f'''
#eval IO.FS.writeBinFile "{target}.conntell" ⟨(fetchImage .{profile}).toArray⟩
#eval IO.FS.writeFile "{target}.map" (reprStr (let m := linkMap .{profile}
  (sites .{profile}, m.entry.toNat, m.incoming.map edge,
    m.nested.map fun c => (kind c.kind, c.entry.toNat, edge c.edge))))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.conntell"
    for target in profiles:
        require(digest(job.out / f"{target}.conntell") == digest(image), "ConnTell image differs across OS builds")
    return image, {k: ast.literal_eval((job.out / f"{k}.map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    roster = ["quic_room", "quic_action", "quic_conn_handle", "quic_copy", "quic_copy",
              "quic_stream_at", "quic_stream_tell", "quic_room", "quic_action",
              "quic_room", "quic_action", "quic_conn_handle"]
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, children = registrations[target]
        require(len(callers) == 1, "unexpected ConnTell callers")
        require([e[0] for e in children] == roster, "unexpected ConnTell calls")
        actual = {}
        for name in set(roster):
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"], f"wrong {name} build")
            location = int(row["linked_entry"], 16)
            for edge in row["placement"]["calls"]:
                if edge["caller"] == "quic_conn_tell":
                    pc = (location + edge["offset"] if name == "quic_copy"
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
            width = sites[sites.index(end) + 1] - end
            resume = edge["continuation_bytes"]
            if name == "quic_stream_at":
                width = sites[sites.index(end) + 2] - end
                require(len(after) == width, "missing stream-slot materialization")
            require((fn, location) == (name, dest) and bytes.fromhex(edge["bytes"]) == bytes(raw)
                    and bytes.fromhex(resume) == bytes(after[:width]), f"child disagrees on {name} call")
            if name != "quic_copy":
                require(int(edge["continuation"], 16) == entry + end, f"wrong {name} return PC")
            if name not in ("quic_copy", "quic_stream_at"):
                head = bytes.fromhex(edge["setup_bytes"])
                offset = int(edge["setup"], 16) - entry
                require(0 <= offset < off and offset in sites and data[offset:off] == head,
                        f"wrong {name} argument window")
                if name in ("quic_conn_handle", "quic_stream_tell"):
                    require(head == bytes(setup), f"wrong {name} arguments")
            nested[pc] = dest
        require(not actual and len(nested) == len(roster), "unmatched child calls")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "ConnTell",
                                     sites, reg, setups=setups, nested=nested)
    return placements

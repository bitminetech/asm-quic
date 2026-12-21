"""Check the ACK processor's caller and all direct child registrations."""
import ast

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "OnAckMap.lean"
    code = """import Expected.QuicOnAckLinked
open Quic.OnAck.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
def kind : Callee → String
  | .space => "quic_space"
  | .recordAt => "quic_record_at"
  | .gone => "quic_record_gone"
  | .rtt => "quic_rtt_sample"
  | .detect => "quic_detect_loss"
  | .growth => "quic_cc_acked"
  | .tidy => "quic_ring_tidy"
  | .timer => "quic_set_loss_timer"
"""
    for target, profile in profiles.items():
        code += f'''
#eval IO.FS.writeBinFile "{target}.onack" ⟨(fetchImage .{profile}).toArray⟩
#eval IO.FS.writeFile "{target}.map" (reprStr (let m := linkMap .{profile}
  (sites .{profile}, m.entry.toNat, m.incoming.map edge,
    m.nested.map fun c => (kind c.kind, c.entry.toNat, edge c.edge))))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.onack"
    for target in profiles:
        require(digest(job.out / f"{target}.onack") == digest(image), "OnAck image differs across OS builds")
    return image, {k: ast.literal_eval((job.out / f"{k}.map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    roster = ["quic_space", "quic_record_at", "quic_record_gone", "quic_rtt_sample",
              "quic_detect_loss", "quic_record_at", "quic_cc_acked", "quic_ring_tidy",
              "quic_space", "quic_set_loss_timer"]
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, children = registrations[target]
        require(len(callers) == 1, "unexpected OnAck callers")
        require([e[0] for e in children] == roster, "unexpected OnAck calls")
        actual = {}
        for name in set(roster):
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"], f"wrong {name} build")
            location = row["linked_entry"] if name == "quic_space" else int(row["linked_entry"], 16)
            for edge in row["placement"]["calls"]:
                if edge["caller"] == "quic_on_ack":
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
            require((fn, location) == (name, dest) and bytes.fromhex(edge["bytes"]) == bytes(raw)
                    and bytes.fromhex(resume) == bytes(after), f"child disagrees on {name} call")
            if name != "quic_space":
                require(int(edge["continuation"], 16) == entry + end, f"wrong {name} return PC")
            if name in ("quic_record_gone", "quic_detect_loss", "quic_set_loss_timer"):
                require(int(edge["setup"], 16) == entry + start and
                        bytes.fromhex(edge["setup_bytes"]) == bytes(setup), f"wrong {name} arguments")
            nested[pc] = dest
        require(not actual and len(nested) == len(roster), "unmatched child calls")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "OnAck",
                                     sites, reg, setups=setups, nested=nested)
    return placements

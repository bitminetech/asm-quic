"""Check the packet frame writer's caller and all direct child registrations."""
import ast
from check_may_elicit_baseline import check_callee

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "FramesOutMap.lean"
    code = """import Expected.QuicFramesOutLinked
open Quic.FramesOut.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
def kind : Callee → String
  | .admission => "quic_may_elicit"
  | .varint => "quic_vput"
  | .pending => "quic_app_pending"
  | .ack => "quic_ack_frame"
  | .space => "quic_space"
  | .length => "quic_vput2"
  | .copy => "quic_copy"
  | .record => "quic_add_ref"
  | .application => "quic_app_frames"
  | .mark => "quic_elicit"
"""
    for target, profile in profiles.items():
        code += f'''
#eval IO.FS.writeBinFile "{target}.framesout" ⟨(fetchImage .{profile}).toArray⟩
#eval IO.FS.writeFile "{target}.map" (reprStr (let m := linkMap .{profile}
  (sites .{profile}, m.entry.toNat, m.incoming.map edge,
    m.nested.map fun c => (kind c.kind, c.entry.toNat, edge c.edge))))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.framesout"
    for target in profiles:
        require(digest(job.out / f"{target}.framesout") == digest(image), "FramesOut image differs across OS builds")
    return image, {k: ast.literal_eval((job.out / f"{k}.map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    roster = ["quic_app_pending", "quic_ack_frame", "quic_vput", "quic_space",
              "quic_space", "quic_may_elicit", "quic_vput", "quic_vput2",
              "quic_copy", "quic_add_ref", "quic_elicit", "quic_app_frames",
              "quic_may_elicit", "quic_elicit"]
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, children = registrations[target]
        require([e[0] for e in children] == roster, "unexpected FramesOut calls")
        actual = {}
        for name in set(roster):
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"], f"wrong {name} build")
            if name == "quic_may_elicit":
                rings = [r for r in records if r["function"] == "quic_ring_free" and
                         r["isa"] == isa and r["os"] == system]
                require(len(rings) == 1, "missing unique quic_ring_free registration")
                check_callee(row, rings[0])
            location = row["linked_entry"] if name == "quic_space" else int(row["linked_entry"], 16)
            for edge in row["placement"]["calls"]:
                if edge["caller"] == "quic_frames_out":
                    pc = (location + edge["offset"] if name in ("quic_space", "quic_copy")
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
            resume = edge["continuation"] if name == "quic_space" else edge["continuation_bytes"]
            require((fn, location) == (name, dest) and bytes.fromhex(edge["bytes"]) == bytes(raw)
                    and bytes.fromhex(resume) == bytes(after[:width]), f"child disagrees on {name} call")
            if name not in ("quic_copy", "quic_space"):
                require(int(edge["continuation"], 16) == entry + end, f"wrong {name} return PC")
            if name in ("quic_app_pending", "quic_ack_frame", "quic_app_frames", "quic_add_ref"):
                require(int(edge["setup"], 16) == entry + start and
                        bytes.fromhex(edge["setup_bytes"]) == bytes(setup), f"wrong {name} arguments")
            if name in ("quic_ack_frame", "quic_app_frames"):
                require(bytes.fromhex(edge["continuation_span"]) == bytes(after), f"wrong {name} result consumer")
            nested[pc] = dest
        require(not actual and len(nested) == len(roster), "unmatched child calls")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "FramesOut",
                                     sites, reg, setups=setups, nested=nested)
    return placements

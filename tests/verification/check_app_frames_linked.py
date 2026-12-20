"""Check the application frame writer's caller and all direct child registrations."""
import ast
from check_may_elicit_baseline import check_callee

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "AppFramesMap.lean"
    code = """import Expected.QuicAppFramesLinked
open Quic.AppFrames.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
def kind : Callee → String
  | .admission => "quic_may_elicit"
  | .varint => "quic_vput"
  | .index => "quic_stream_at"
  | .record => "quic_add_ref"
  | .stream => "quic_stream_out"
  | .mark => "quic_elicit"
"""
    for target, profile in profiles.items():
        code += f'''
#eval IO.FS.writeBinFile "{target}.appframes" ⟨(fetchImage .{profile}).toArray⟩
#eval IO.FS.writeFile "{target}.map" (reprStr (let m := linkMap .{profile}
  (sites .{profile}, m.entry.toNat, m.incoming.map edge,
    m.nested.map fun c => (kind c.kind, c.entry.toNat, edge c.edge))))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.appframes"
    for target in profiles:
        require(digest(job.out / f"{target}.appframes") == digest(image), "AppFrames image differs across OS builds")
    return image, {k: ast.literal_eval((job.out / f"{k}.map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    control = ["quic_may_elicit", "quic_vput", "quic_add_ref", "quic_elicit"]
    roster = (["quic_may_elicit", "quic_add_ref", "quic_elicit",
               "quic_may_elicit", "quic_elicit"] + control * 3 + ["quic_stream_at", "quic_stream_out"])
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, children = registrations[target]
        require([e[0] for e in children] == roster, "unexpected AppFrames calls")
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
            for edge in row["placement"]["calls"]:
                if edge["caller"] == "quic_app_frames":
                    pc = int(edge["site"], 16)
                    require(pc not in actual, "duplicate registered child site")
                    actual[pc] = (name, int(row["linked_entry"], 16), edge)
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
            width = len(after) if name == "quic_stream_at" else sites[sites.index(end) + 1] - end
            require((fn, location) == (name, dest) and bytes.fromhex(edge["bytes"]) == bytes(raw)
                    and int(edge["continuation"], 16) == entry + end
                    and bytes.fromhex(edge["continuation_bytes"]) == bytes(after[:width]),
                    f"child disagrees on {name} call")
            if name in ("quic_stream_out", "quic_add_ref"):
                require(bytes.fromhex(edge["setup_bytes"]) == bytes(setup), f"wrong {name} arguments")
            if name == "quic_stream_out":
                require(bytes.fromhex(edge["continuation_span"]) == bytes(after), "wrong stream result consumer")
            nested[pc] = dest
        require(not actual and len(nested) == len(roster), "unmatched child calls")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "AppFrames",
                                     sites, reg, setups=setups, nested=nested)
    return placements

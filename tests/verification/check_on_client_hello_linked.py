"""Check the handler's linked sites and match them to the five callee registrations."""
import ast
from hashlib import sha256

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "ClientHelloMap.lean"
    code = """import Expected.QuicOnClientHelloLinked
open Quic.OnClientHello.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
def kind : Callee → String
  | .rd8 => "quic_rd8"
  | .signature => "quic_sigalgs_ok"
  | .rd16 => "quic_rd16"
  | .alpn => "quic_alpn_libp2p"
  | .params => "quic_tp_read"
"""
    for target, profile in profiles.items():
        code += f'''
#eval IO.FS.writeBinFile "{target}.hello" ⟨(fetchImage .{profile}).toArray⟩
#eval IO.FS.writeFile "{target}.map" (reprStr (let m := linkMap .{profile}
  (sites .{profile}, m.entry.toNat, m.incoming.map edge,
    m.nested.map fun c => (kind c.kind, c.entry.toNat, edge c.edge))))
'''
    src.write_text(code)
    job.run("lean", src)
    image = job.out / f"linux-{isa}.hello"
    for target in profiles:
        require(digest(job.out / f"{target}.hello") == digest(image), "ClientHello image differs across OS builds")
    return image, {k: ast.literal_eval((job.out / f"{k}.map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    short, word = "quic_rd8", "quic_rd16"
    roster = [word, short, word, word, short, short, word, word, word, short] + [word] * 6
    roster.extend(["quic_sigalgs_ok", "quic_alpn_libp2p", "quic_tp_read"])
    placements = {}
    data = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        sites, entry, callers, children = registrations[target]
        require([e[0] for e in children] == roster, "unexpected ClientHello calls")
        actual = {}
        for name in set(roster):
            rows = [r for r in records if r["function"] == name and r["isa"] == isa and r["os"] == system]
            require(len(rows) == 1, f"missing unique {name} registration")
            row, = rows
            require(row["proof"] == "equal" and row["source_commit"] == args.source and
                    row["artifact_sha256"] == info["sha256"], f"wrong {name} build")
            for edge in row["placement"]["calls"]:
                if edge["caller"] == "quic_on_client_hello":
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
            first_width = sites[sites.index(end) + 1] - end
            require((fn, location) == (name, dest) and bytes.fromhex(edge["bytes"]) == bytes(raw)
                    and int(edge["continuation"], 16) == entry + end
                    and bytes.fromhex(edge["continuation_bytes"]) == bytes(after[:first_width]),
                    f"child disagrees on {name} call")
            if name == "quic_alpn_libp2p":
                require(sha256(span).hexdigest() == edge["adapter_sha256"], "ALPN setup differs")
            if name == "quic_tp_read":
                require(bytes.fromhex(edge["setup_bytes"]) == bytes(setup) and
                        bytes.fromhex(edge["continuation_span"]) == bytes(after), "reader setup differs")
            nested[pc] = dest
        require(not actual and len(nested) == len(roster), "unmatched child calls")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(model), "OnClientHello",
                                     sites, reg, setups=setups, nested=nested)
    return placements

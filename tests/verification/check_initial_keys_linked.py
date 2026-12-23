"""Check the public Initial key API, its dispatcher and the nested derivation."""
import ast

from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = [k for k in PROFILES if k.endswith("-" + isa)]
    src = job.out / "InitialKeysMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicInitialKeys{arch}Registered
open Quic.InitialKeys.Registered
def edge (e : Quic.InitialDerive.Registered.Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.InitialKeys.{arch}.registered{os}"
        code += f'''
#eval IO.FS.writeBinFile "{target}.initial-keys" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.initial-keys-map" (reprStr (let p := ({instance}).profile
  let d := dispatch p
  let l := child p
  (sites p, d.entry.toNat, d.call.toNat, d.setup.map UInt8.toNat,
   d.instruction.map UInt8.toNat, d.continuation.map UInt8.toNat, l.entry.toNat, l.callers.map edge)))
'''
    src.write_text(code)
    job.run("lean", src)
    return job.out / f"linux-{isa}.initial-keys", {
        k: ast.literal_eval((job.out / f"{k}.initial-keys-map").read_text()) for k in profiles}


def check(args, manifest, model, registrations, records):
    placements = {}
    for target, info in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        wrapper = model.parent / f"{target}.initial-keys"
        data = wrapper.read_bytes()
        sites, entry, call, head, op, ret, child, callers = registrations[target]
        require(len(callers) == 2, "wrong derivation caller count")
        pc, setup, raw, after = callers[0]
        off = pc - entry
        start, end = off - len(setup), off + len(raw)
        require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                "misaligned derivation call")
        require(data[start:end + len(after)] == bytes(setup + raw + after), "call window differs")
        rows = [r for r in records if r["function"] == "quic_initial_derive" and
                r["isa"] == isa and r["os"] == system]
        require(len(rows) == 1, "missing unique quic_initial_derive registration")
        row, = rows
        require(row["proof"] == "equal" and row["source_commit"] == args.source and
                row["artifact_sha256"] == info["sha256"] and int(row["linked_entry"], 16) == child,
                "wrong derivation build or placement")
        caller = "_quic_initial_keys" if system == "macos" else "quic_initial_keys"
        edges = [c for c in row["placement"]["calls"] if c["caller"] == caller]
        require(len(edges) == 1, "wrong number of calls from Initial API")
        edge, = edges
        require(int(edge["site"], 16) == pc and int(edge["setup"], 16) == entry + start and
                int(edge["continuation"], 16) == entry + end and
                bytes.fromhex(edge["setup_bytes"]) == bytes(setup) and
                bytes.fromhex(edge["bytes"]) == bytes(raw) and
                bytes.fromhex(edge["continuation_bytes"]) == bytes(after) and
                bytes.fromhex(edge["continuation_span"]) == bytes(after),
                "derivation caller disagrees with the registered window")
        placements[target] = measure(args.objdump, path, target, data, digest(wrapper), "InitialKeys",
                                     sites, [(entry, call, op, ret)], setups={call: bytes(head)},
                                     nested={pc: child})
    return placements

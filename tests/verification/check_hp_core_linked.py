"""Check the header mask wrapper, both incoming calls and the complete AES dependency."""
import ast

import check_aes_dependency as aes
from check_registered_leaves import PROFILES, measure
from ci_modules import digest, require


def extract(job, isa):
    profiles = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    src = job.out / "HpCoreMap.lean"
    arch = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}[isa]
    code = f"""import Expected.QuicHpCore{arch}Registered
open Quic.HpCore.Registered
def edge (e : Edge) :=
  (e.site.toNat, e.setup.map UInt8.toNat, e.call.map UInt8.toNat, e.resume.map UInt8.toNat)
"""
    for target in profiles:
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        instance = f"Quic.HpCore.{arch}.registered{os}"
        profile = f"({instance}).profile"
        code += f'''
#eval IO.FS.writeBinFile "{target}.hp-core" ⟨({instance}).wrapper.toArray⟩
#eval IO.FS.writeFile "{target}.hp-core-map" (reprStr (let m := linkMap {profile}
  (sites {profile}, m.entry.toNat, m.callers.map edge, m.calls.map edge,
   (aesEntry {profile}).toNat)))
'''
    src.write_text(code)
    job.run("lean", src)
    maps = {
        k: ast.literal_eval((job.out / f"{k}.hp-core-map").read_text()) for k in profiles}
    return job.out / f"linux-{isa}.hp-core", (maps, aes.extract(job, isa))


def check(args, manifest, model, registration):
    registrations, table = registration
    placements = {}
    for target, info in manifest["artifacts"].items():
        _, isa = target.split("-")
        path = args.artifact_root / info["path"]
        require(isa == args.isa and digest(path) == info["sha256"], "wrong linked runner")
        wrapper = model.parent / f"{target}.hp-core"
        data = wrapper.read_bytes()
        sites, entry, callers, calls, ctr = registrations[target]
        require(len(callers) == 2 and len(calls) == 1, "unexpected header mask call count")
        (pc, setup, raw, after), = calls
        off = pc - entry
        start, end = off - len(setup), off + len(raw)
        require(setup and after and all(i in sites for i in (start, off, end, end + len(after))),
                "misaligned call window")
        require(data[start:end + len(after)] == bytes(setup + raw + after), "call window differs")
        linked = aes.check(args.objdump, path, target, table)
        require(linked[aes.SYMBOLS[0]][0] == ctr, "wrong AES placement")
        reg = [(entry, pc, op, ret) for pc, _, op, ret in callers]
        setups = {pc: bytes(head) for pc, head, _, _ in callers}
        placements[target] = measure(args.objdump, path, target, data, digest(wrapper), "HpCore",
                                     sites, reg, setups=setups, nested={pc: ctr}, children=linked.values())
    return placements

"""Bind the admission theorem, its eleven callers and the checked ring implementation."""
import ast
from hashlib import sha256

from check_elicit_baseline import PROFILE
from check_may_elicit_linked import (CALL_OFFSET, CALL_SIZE, CALLERS, GATE, RING,
                                     check, direct_target, disassemble, image_at)
from ci_modules import require

MODELS = {
    "x86_64": ("X86", "X86Frame", "machine"),
    "arm64": ("ARM64", "ARM64Frame", "machine"),
    "riscv64": ("RV", "RVImage", "machine"),
}
FORMATS = {"linux": "ELF", "windows": "PE", "macos": "Mach-O"}


def extract(job, expected, prefix, manifest, isa):
    source = job.out / "Admission.lean"
    image = job.out / "MayElicit.bin"
    # Project the bytes of the actual expected machine for each target. Only
    # the pure encoding is executed in the evaluator, including on Sail.
    body = {"arm64": "(words.flatMap Arm64.Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)",
            "x86_64": "prefixBytes ++ middleBytes ++ exitBytes",
            "riscv64": "bytes.map UInt8.ofBitVec"}[isa]
    with source.open("w") as f:
        f.write(f"import {expected}\nopen Quic.MayElicit {prefix}\n")
        f.write(f'def gateBytes : List UInt8 := {body}\n'
                f'#eval IO.FS.writeBinFile "{image.name}" ⟨gateBytes.toArray⟩\n')
        for target in manifest["artifacts"]:
            system = target.split("-")[0]
            machine = "machine" if isa == "riscv64" else f"(machine .{system})"
            profile = PROFILE[target]
            f.write(f'example : {machine}.image = gateBytes := rfl\n'
                    f'#eval IO.FS.writeFile "Admission-{target}" (reprStr ('
                    f'(coordinates .{profile}).gate.toNat, (coordinates .{profile}).ring.toNat, '
                    f'(coordinates .{profile}).call.toNat, '
                    f'((Resources.prefixRows .{profile} ++ Resources.suffixRows .{profile}).map '
                    f'Resources.Row.pc)))\n')
    job.run("lean", source)
    return image


def placements(args, manifest, image):
    isa = args.isa
    gate = image.read_bytes()
    # RingFree has already been checked against its model, including the
    # terminal fetch padding on RV64. The disassembled symbol excludes that pad.
    ring = (image.parent / "RingFree.bin").read_bytes()
    body = ring[:-2] if isa == "riscv64" else ring
    result = {}
    for target, artifact in manifest["artifacts"].items():
        runner = args.artifact_root / artifact["path"]
        start, callee, site, offsets = ast.literal_eval((image.parent / f"Admission-{target}").read_text())
        symbols, instructions, _ = disassemble(args.objdump, runner, isa)
        require((symbols[GATE], symbols[RING]) == (start, callee), "wrong loaded gate or ring entry")
        require(image_at(instructions, start, len(gate)) == gate, "gate bytes differ from Lean")
        require([pc - start for pc in sorted(instructions) if start <= pc < start + len(gate)] == offsets,
                "gate instruction partition differs from the observed schedule")
        placement = check(args.objdump, runner, target, gate, body)
        require(placement["ring_call"]["site"] == hex(site), "wrong linked call site")
        placement.update(format=FORMATS[target.split("-")[0]], calls=placement.pop("incoming"),
                         ring_sha256=sha256(ring).hexdigest(), image_sha256=placement.pop("body_sha256"))
        result[target] = placement
    return result


def check_callee(gate, ring):
    require(gate["function"] == GATE and ring["function"] == RING, "wrong admission dependency")
    for field in ("isa", "os", "source_commit", "artifact_sha256", "boundary", "proof"):
        require(gate[field] == ring[field], f"mismatched ring {field}")
    p, q = gate["placement"], ring["placement"]
    require(p["ring_entry"] == q["entry"] and p["ring_sha256"] == ring["image_sha256"],
            "admission references a different ring implementation")
    require(len(p["calls"]) == sum(CALLERS.values()) and len(q["calls"]) == 1,
            "wrong admission call count")
    edge = p["ring_call"]
    require(edge["caller"] == GATE and all(edge[k] == q["calls"][0][k] for k in (
        "site", "caller", "bytes", "displacement", "continuation", "continuation_bytes")),
        "mismatched admission call or continuation")
    isa = gate["isa"]
    site = int(p["entry"], 16) + CALL_OFFSET[isa]
    require(hex(site) == edge["site"] and hex(site + CALL_SIZE[isa]) == edge["continuation"] and
            hex(direct_target(isa, site, bytes.fromhex(edge["bytes"]))) == q["entry"],
            "invalid admission transfer")

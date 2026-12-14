"""Bind certificate entry points, caller argument setup and RV64 data loads."""
import ast
import hashlib

from check_close_timer_baseline import PROFILES
from check_der_digits_linked import ARGUMENTS as DIGITS
from check_ext_understood_linked import ARGUMENTS as EXTENSION
from check_low_s_linked import riscv_table_target
from check_put16_linked import check_ranges, elf_ranges
from check_registered_leaves import measure
from ci_modules import digest, require

CALLS = {
    "DerDigits": {
        "arm64": "d1ffff97 bbffff97 a8ffff97 98ffff97 88ffff97 78ffff97 68ffff97",
        "riscv64": "eff09ff6 eff09ff2 eff0ffee eff0ffeb eff0ffe8 eff0bfe5 eff05fe2",
        "x86_64": "e865ffffff e811ffffff e8c2feffff e883feffff e844feffff e801feffff e8c1fdffff"
    },
    "ExtUnderstood": {
        "arm64": "0f000094",
        "riscv64": "eff01fd7",
        "x86_64": "e80bfcffff"
    },
    "CertAlg": {
        "arm64": "60fbff97",
        "riscv64": "eff0ef84",
        "x86_64": "e825ecffff"
    },
    "LowS": {
        "arm64": "1cfcff97",
        "riscv64": "eff00faf",
        "x86_64": "e8d2efffff"
    }
}

# Argument setup immediately before the call and the instruction consuming status.
ARGUMENTS = {
    "CertAlg": {"arm64": ("0140009102e30091", "203400b5"), "riscv64": ("9305050113068b03", "6315054e"),
                "x86_64": ("488d7710498d5538", "4885c0")},
    "LowS": {"arm64": ("e0c22391", "e00e00b5"), "riscv64": ("85639383038f33857a00", "6316051c"),
             "x86_64": ("498dbc24f0080000", "4885c0")},
}


def window(name, isa, i):
    if name == "DerDigits":
        span, two, extra, stage, four_count, count, setup, resume = DIGITS[isa]
        copy = (extra if i == 0 else two) if isa == "x86_64" else two + (extra if i == 0 else ())
        return "".join((span[i], *copy, *stage, four_count if i == 0 else count, *setup)), resume
    if name == "ExtUnderstood":
        setup, resume = EXTENSION[isa]
        return "".join(setup), resume
    return ARGUMENTS[name][isa]


def extract(job, expected, prefix, isa):
    name = prefix.split(".")[1]
    targets = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    lines = [f"import {expected}", f"open Quic.{name} Quic.Put24.Contract"]
    sites = {"arm64": f"(List.range {prefix}.words.length).map (· * 4)",
             "x86_64": f"{prefix}.offsets", "riscv64": f"{prefix}.sites"}[isa]
    calls = "linkedCalls p" if name == "DerDigits" else "[linkedCall p]"
    extra = "([] : List Nat)"
    if isa == "riscv64":
        if name == "LowS":
            extra = "[halfOffset, orderOffset]"
        elif name == "DerDigits":
            extra = f"{prefix}.fetchBytes.map BitVec.toNat"
    for target, profile in targets.items():
        model = f"{prefix}.registered" if isa == "riscv64" else f"({prefix}.registered .{target.split('-')[0]})"
        lines.append(f'#eval IO.FS.writeBinFile "{target}.cert" ⟨{model}.image.toArray⟩')
        lines.append(f'#eval IO.FS.writeFile "{target}.sites" (reprStr (let p := Profile.{profile}; '
                     f'((linkedEntry p).toNat, ({calls}).map BitVec.toNat, {sites}, imageExtent p, {extra})))')
    src = job.out / "CertificateRegistration.lean"
    src.write_text("\n".join(lines) + "\n")
    job.run("lean", src)
    model = job.out / f"linux-{isa}.cert"
    for target in targets:
        require(digest(model) == digest(job.out / f"{target}.cert"), "certificate leaf image differs")
    return model, name, {t: ast.literal_eval((job.out / f"{t}.sites").read_text()) for t in targets}


def check(args, manifest, model, name, registrations):
    placements = {}
    isa = args.isa
    for target, info in manifest["artifacts"].items():
        path = args.artifact_root / info["path"]
        entry, pcs, sites, extent, extra = registrations[target]
        reg, setups = [], {}
        for i, (pc, raw) in enumerate(zip(pcs, CALLS[name][isa].split(), strict=True)):
            setup, resume = window(name, isa, i)
            setups[pc] = bytes.fromhex(setup)
            reg.append((entry, pc, list(bytes.fromhex(raw)), list(bytes.fromhex(resume))))
        image, tail, tables = model.read_bytes(), b"", []
        if name == "LowS" and isa == "riscv64":
            image, constants = image[:extent], image[extent:]
            require(len(constants) == 64 and len(extra) == 2, "incorrect scalar table sizes")
            data = path.read_bytes()
            regions, relocs = elf_ranges(data, isa)
            instructions = {off: (image[off:off+4],) for off in sites}
            for i, (site, offset) in enumerate(zip((32, 84), extra, strict=True)):
                require(riscv_table_target(instructions, site) == offset, "incorrect table displacement")
                raw = constants[32*i:32*i+32]
                check_ranges(data, regions, relocs, [(entry + offset, raw)], 4096)
                tables.append(dict(site=hex(entry + site), entry=hex(entry + offset),
                                   sha256=hashlib.sha256(raw).hexdigest()))
        if name == "DerDigits" and isa == "riscv64":
            require(bytes(extra[:-2]) == image, "unexpected digit parser fetch granule")
            tail = bytes(extra[-2:])
        require(len(image) + len(tail) == extent, "incorrect certificate fetch extent")
        row = measure(args.objdump, path, target, image, digest(model), name, sites, reg,
                      setups=setups, fetch_tail=tail)
        placements[target] = dict(row, tables=tables)
    return placements

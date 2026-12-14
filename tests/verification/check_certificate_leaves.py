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

# Hash each ordered list of instruction windows. A window covers up to the
# preceding eight instructions in the caller, the call and its continuation.
WINDOWS = {
    "DerIntGet": {
        "arm64": "0adbd2e9e6fb307fc4ddc2c7a1751daa9ecba39957e43611c8258cca1f472ba7",
        "x86_64": "34c0201e1c2637e8863fe8e1ab051a8f1ef79387ec75e791f66dccaa06ee13c1",
        "riscv64": "294a6c36306d6b723efd7aec2c3eb0a7a23437550b2b27355eebe4f39a9030fa"
    },
    "DerIntPut": {
        "arm64": "f92a5451a73b4f6de33c3a5759f2d6d5c19dd603ee5951197459d8b0f666d056",
        "x86_64": "2fcf5b38be5f291d413b8827bee12cdec36c0535a2a36d9d06adf4e2f05a5781",
        "riscv64": "cbf1dda3cb2689ff6b8278347bea1c844976b540f827f97012788b8a9a4960d4"
    },
    "DerNext": {
        "arm64": "92cde27aa0a536ab2464b62293e893fd22cd58738a48bf8b9db3e505f7e250a5",
        "x86_64": "9ec9a53fcac9421f23ad329099b5e59d3975ef77efdc483c73d143a5e68e4910",
        "riscv64": "c69d21f54dc2a2c295aee606ee0fbb6e0b46c3693ac0a40719fa5b2fd3c17c94"
    },
    "DerTake": {
        "arm64": "5cef2c23dc44e8d8aaedd096483c623504a7f688d9ea13ab2582640b66aad608",
        "x86_64": "75bbf398adb9082213e7629fb3ae23d78214d0202d61f78d765724a3fa68e1de",
        "riscv64": "453353d953886756f97eff115b0b71d0d44ceb7b482c758c096e5ce903db38af"
    },
    "DerWrap": {
        "arm64": "ddc231de955d9e863ab0a0336ba7d8f2f96320e6464b0c94590fe42f9fd56528",
        "x86_64": "90d60c44a0e4887ec9a4f4bc594a73b1a9b73c484a843c336a5a9c153765ec8d",
        "riscv64": "70a8744e9f21049d0acd979bbcd67449f5ecec359c2e1906b0ca7b867d58fc2b"
    },
    "PbKey": {
        "arm64": "b3827096e2fb45328cbb1afdc4759c7b05b7cdb291f09a374fdb268ca94da474",
        "x86_64": "079eb1c4c774a90aa5066936187b966c47bd51c58d9f00024391abe8bdc6efad",
        "riscv64": "c896c05d4d2fbde8d95a00be821f2e05fa489c2ddf80cc9fae54596e8c6de116"
    }
}

ALIGNED = ("DerNext", "DerTake")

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
    calls = ("linkedCalls p" if name in ("DerDigits", "DerIntGet", "DerIntPut", "DerNext", "DerTake", "DerWrap")
             else "[linkedCall p]")
    field = "registered"
    extent = "imageExtent p"
    if name in ALIGNED:
        field = "alignedModel"
        sites = f"prefixSites p ++ ({sites}).map (prefixSize p + ·)"
        extent = "prefixSize p + imageExtent p"
    if name == "DerWrap":
        field = "machine"
    extra = "([] : List Nat)"
    if isa == "riscv64":
        if name == "LowS":
            extra = "[halfOffset, orderOffset]"
        elif name == "DerDigits":
            extra = f"{prefix}.fetchBytes.map BitVec.toNat"
    for target, profile in targets.items():
        model = f"{prefix}.{field}" if isa == "riscv64" else f"({prefix}.{field} .{target.split('-')[0]})"
        if name in ("DerIntGet", "DerWrap"):
            extent = f"{model}.image.length"
        lines.append(f'#eval IO.FS.writeBinFile "{target}.cert" ⟨{model}.image.toArray⟩')
        lines.append(f'#eval IO.FS.writeFile "{target}.sites" (reprStr (let p := Profile.{profile}; '
                     f'((linkedEntry p).toNat, ({calls}).map BitVec.toNat, {sites}, {extent}, {extra})))')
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
        if name in WINDOWS:
            image = model.read_bytes()
            require(len(image) == extent, "wrong DER image extent")
            placements[target] = measure(args.objdump, path, target, image, digest(model), name, sites,
                                         (entry, pcs), window_hash=WINDOWS[name][isa])
            continue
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

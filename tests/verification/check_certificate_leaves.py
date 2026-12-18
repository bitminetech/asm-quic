"""Bind certificate entry points, caller argument setup and RV64 data loads."""
import ast
import hashlib

from check_close_timer_baseline import PROFILES
from check_low_s_linked import riscv_table_target
from check_put16_linked import check_ranges, elf_ranges
from check_registered_leaves import measure
from ci_modules import digest, require

# Hash each ordered list of instruction windows. A window covers up to the
# preceding eight instructions in the caller, the call and its continuation.
WINDOWS = {
    "CertSpki": {
        "arm64": "b91fecc31e108d8a8ab059d71176cd25b36c77f0c4431a6dc95bcc94fd440eb9",
        "riscv64": "ac53aba9c66d82065ea2920e2ac43bd3fa91bc53320e85d2c50af866ea680281",
        "x86_64": "24d552f75dd852de8461eec8a7ef35691216b795396cdc64db12967ba6c3906e"
    },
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
        "arm64": "7619ed65f3fa198ef96962870da87a5395190007b7d068f339d36b1ecba713ec",
        "x86_64": "bdaa77a760ff243850dcd7a480066f78ae85071497ecb4717f64906c8fc3fab7",
        "riscv64": "92c807932586903ae7843d4fb8949d2f2428480d873d033ec00168b843c7d11c"
    },
    "DerTake": {
        "arm64": "6a02c0d7b860b9ced5dba6e981ab1fdae76379a018905147ba1e44c4e2c16364",
        "x86_64": "7fa1e3ebd4c3234e02225d1858deb09e77100851602c0fa5b34d2031e28c84e1",
        "riscv64": "402b63ed05b74d4a95670eca3b3adeadcb085b3f0b21ae895f08f9176f17af8e"
    },
    "DerWrap": {
        "arm64": "ddc231de955d9e863ab0a0336ba7d8f2f96320e6464b0c94590fe42f9fd56528",
        "x86_64": "90d60c44a0e4887ec9a4f4bc594a73b1a9b73c484a843c336a5a9c153765ec8d",
        "riscv64": "70a8744e9f21049d0acd979bbcd67449f5ecec359c2e1906b0ca7b867d58fc2b"
    },
    "PbKey": {
        "arm64": "1f667d6654f01e2dc22b890f83d19a5ed3761d7f8fad0b19ea818670a261acba",
        "x86_64": "079eb1c4c774a90aa5066936187b966c47bd51c58d9f00024391abe8bdc6efad",
        "riscv64": "a45e5cddb47cbba832c23765de81c05b030643262d32d715d1959f5a269089d0"
    }
}

ALIGNED = ("DerNext", "DerTake")

CALLS = {
    "DerDigits": {
        "arm64": "c5ffff97",
        "riscv64": "eff0bff3",
        "x86_64": "e830ffffff"
    },
    "ExtUnderstood": {
        "arm64": "20000094",
        "riscv64": "eff09fd9",
        "x86_64": "e88bfcffff"
    },
    "CertAlg": {
        "arm64": "68fbff97",
        "riscv64": "eff0ef88",
        "x86_64": "e875ecffff"
    },
    "LowS": {
        "arm64": "24fcff97",
        "riscv64": "eff00fb3",
        "x86_64": "e812f0ffff"
    }
}

# Argument setup immediately before the call and the instruction consuming status.
ARGUMENTS = {
    "ExtUnderstood": {"arm64": ("fa2700f9e0030191e1230191e2430191", "200100b5"),
                       "riscv64": ("62fd08192c199001", "19e9"),
                       "x86_64": ("4c895c2468488d7c2460488d742468488d542470", "4885c0")},
    "DerDigits": {"arm64": ("f43300f9e0a30191e1830191e20315aa", "7302148b"),
                  "riscv64": ("caf8a8188c184e86", "ca94"),
                  "x86_64": ("48892c24488d7c24084889e64c89e2", "4801eb")},
    "CertAlg": {"arm64": ("0140009102e30091", "603500b5"), "riscv64": ("9305050113068b03", "631f0550"),
                "x86_64": ("488d7710498d5538", "4885c0")},
    "LowS": {"arm64": ("e0c22391", "c00e00b5"), "riscv64": ("85639383038f33857a00", "6315051c"),
             "x86_64": ("498dbc24f0080000", "4885c0")},
}


def window(name, isa, i):
    return ARGUMENTS[name][isa]


def extract(job, expected, prefix, isa):
    name = prefix.split(".")[1]
    targets = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    lines = [f"import {expected}", f"open Quic.{name} Quic.Put24.Contract"]
    sites = {"arm64": f"(List.range {prefix}.words.length).map (· * 4)",
             "x86_64": f"{prefix}.offsets", "riscv64": f"{prefix}.sites"}[isa]
    calls = ("linkedCalls p" if name in ("CertSpki", "DerDigits", "DerIntGet", "DerIntPut", "DerNext", "DerTake", "DerWrap")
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

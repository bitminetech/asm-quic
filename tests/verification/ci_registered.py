"""Model images and linked-site witnesses exported from reviewed Expected modules."""
import ast

import check_cc_lost_baseline as lost
import check_copy_linked as copy
import check_zero_linked as zero
import check_mask_header_baseline as mask
import check_nonce_baseline as nonce
import check_pn_decode_baseline as pn
import check_pto_period_baseline as pto
import check_record_at_baseline as record
import check_rtt_sample_baseline as rtt
import check_vget_baseline as vget
import check_vput_baseline as vput
from ci_modules import digest, require

REGISTERED = {
    "RecordAt": (record, "recovery", False),
    "Nonce": (nonce, "packet-protection", False),
    "PNDecode": (pn, "packet-protection", False),
    "MaskHeader": (mask, "packet-protection", False),
    "Vget": (vget, "node", False),
    "Vput": (vput, "packets", False),
    "PTOPeriodUncapped": (pto, "connections", False),
    "CCLost": (lost, "recovery", False),
    "RTTSample": (rtt, "recovery", False),
    "Copy": (copy, "node", False),
    "Zero": (zero, "node", False),
}


def model_info(driver, isa):
    if driver in (copy, zero):
        return {"arm64": ("ARM64", "ARM64", "image"),
                "x86_64": ("X86", "X86_64", "image"),
                "riscv64": ("RISCV64", "RISCV64", "imageBytes")}[isa]
    parts = driver.MODELS[isa]
    if driver in (lost, rtt):
        return parts[0], parts[0], "equalRequirements.image"
    if driver in (vget, vput, pto):
        return parts[0], parts[0], parts[1]
    return parts[:3]


def statements(name, prefix, system):
    if name == "PTOPeriodUncapped":
        return f"{prefix}.{system.capitalize()}Baseline", f"{prefix}.{system}_baseline_equal"
    return f"{prefix}.{system.capitalize()}Expected", f"{prefix}.{system}_equal"


def extract_memory(job, expected, prefix, isa):
    registered = prefix.rsplit(".", 1)[0] + ".Registered"
    code = f"import {expected}\n"
    targets = {k: v for k, v in record.PROFILE.items() if k.endswith("-" + isa)}
    for target, profile in targets.items():
        model = f"({prefix}.registered .{target.split('-')[0]})"
        image = f"{prefix}.image"
        padding = "([] : List Nat)"
        if isa == "riscv64":
            model = f"{prefix}.registered"
            image = f"(({prefix}.imageBytes.take {prefix}.bodyLength).map UInt8.ofBitVec)"
            padding = f"(({prefix}.imageBytes.drop {prefix}.bodyLength).map BitVec.toNat)"
        code += (f"example : {model}.image = {image} := rfl\n"
                 f'#eval IO.FS.writeFile "{target}.txt" (reprStr ('
                 f'{registered}.callCount .{profile}, ({prefix}.ordinary 0).map BitVec.toNat, {padding}))\n')
    code += f'#eval IO.FS.writeBinFile "model.bin" ⟨{image}.toArray⟩\n'
    extract = job.out / "Memory.lean"
    extract.write_text(code)
    job.run("lean", extract)
    return job.out / "model.bin", {k: ast.literal_eval((job.out / f"{k}.txt").read_text()) for k in targets}


def extract_sites(job, driver, expected, prefix, image_name, isa):
    if driver in (copy, zero):
        return extract_memory(job, expected, prefix, isa)
    args = job.bin / "lean", job.out, expected, prefix
    if driver in (lost, rtt):
        return driver.extract_registration(*args, isa, driver.MODELS[isa][-1])
    if driver in (vget, vput, pto):
        return driver.extract_registration(*args, image_name, isa, driver.MODELS[isa][-1])
    return driver.extract_registration(*args, image_name, isa)


def check_sites(args, manifest, driver, prefix, extracted):
    image, *data = extracted
    if driver in (copy, zero):
        placements = {}
        for target, info in manifest["artifacts"].items():
            system, isa = target.split("-")
            path = args.artifact_root / info["path"]
            count, sites, padding = data[0][target]
            placement = driver.check(args.objdump, path, target, image.read_bytes())
            calls = placement["calls"]
            require(sites == driver.OFFSETS[isa] and bytes(padding).hex() == placement["fetch_padding"],
                    f"unexpected instruction addresses or fetch padding for {target}")
            require(len({c["offset"] for c in calls}) == len(calls) == count,
                    f"wrong incoming call count for {target}")
            require(all(len(bytes.fromhex(c["bytes"])) == (5 if isa == "x86_64" else 4)
                        and c["continuation_bytes"] for c in calls), f"invalid call or return site for {target}")
            placements[target] = dict(placement, image_sha256=digest(image), retire_sites=sites,
                                      format={"linux": "ELF", "windows": "PE", "macos": "Mach-O"}[system])
        return placements
    if driver is record:
        key = "verification/record-at-x86_64-llvm23.json"
        seal = {"checkers": {key: digest(record.HERE.parent / key)}}
        return driver.bind(args, seal, manifest, args.isa, prefix, image, *data)[0]
    if driver in (lost, rtt):
        return driver.bind(args, manifest, args.isa, prefix, image, *data)[0]
    # Drivers without an LLVM text map compare the instruction sites from
    # their Lean decoders with the full linked disassembly on each target.
    return driver.bind(args, {}, manifest, args.isa, prefix, image, *data)[0]

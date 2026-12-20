"""Bind packet construction, scheduling and frame-reference helpers."""
import ast

from check_close_timer_baseline import PROFILES
from check_registered_leaves import measure
from ci_modules import digest, require

# AddRef and StreamRef quantify over the entry base. Pin each instantiation here.
POSITIONS = {
    "AddRef": {
        "linux-arm64": (0x257d70, [0x258184, 0x2586a0, 0x2587c8, 0x25888c, 0x258950, 0x259160]),
        "linux-riscv64": (0x595b0, [0x59928, 0x59de8, 0x59f34, 0x59fe6, 0x5a098, 0x5a7c0]),
        "linux-x86_64": (0x249a60, [0x249ec8, 0x24a3a7, 0x24a50c, 0x24a5ed, 0x24a6ce, 0x24af45]),
        "macos-arm64": (0x100018c90, [0x1000190a4, 0x1000195c0, 0x1000196e8, 0x1000197ac, 0x100019870, 0x10001a080]),
        "macos-x86_64": (0x1000198e0, [0x100019d48, 0x10001a227, 0x10001a38c, 0x10001a46d, 0x10001a54e, 0x10001adc5]),
        "windows-arm64": (0x140022270, [0x140022684, 0x140022ba0, 0x140022cc8, 0x140022d8c, 0x140022e50, 0x140023660]),
        "windows-x86_64": (0x140024130, [0x140024598, 0x140024a77, 0x140024bdc, 0x140024cbd, 0x140024d9e, 0x140025615]),
    },
    "StreamRef": {
        "linux-arm64": (0x258f60, [0x258b68, 0x258c80, 0x258d94]),
        "linux-riscv64": (0x5a620, [0x5a274, 0x5a374, 0x5a474]),
        "linux-x86_64": (0x24ad40, [0x24a8ed, 0x24aa16, 0x24ab48]),
        "macos-arm64": (0x100019e80, [0x100019a88, 0x100019ba0, 0x100019cb4]),
        "macos-x86_64": (0x10001abc0, [0x10001a76d, 0x10001a896, 0x10001a9c8]),
        "windows-arm64": (0x140023460, [0x140023068, 0x140023180, 0x140023294]),
        "windows-x86_64": (0x140025410, [0x140024fbd, 0x1400250e6, 0x140025218]),
    },
}
WINDOWS = {
    "AddRef": {
        "arm64": "e9124f03eb10d8726cc79967ba42c35220ba1089958d97a1f67faf05d755520e",
        "x86_64": "cdd432d739656535d744ad91385335d5724db3f33f837657735074ca7e257080",
        "riscv64": "cbd8b0a6a01a1ad88fc548997084531ea46e80c2abe94da92d8fc58fca6a94b1"
    },
    "StreamRef": {
        "arm64": "076e9d1569c92517efd8b8ce0c30722e7c2a5bce7fcb3a909ad08dff947ea806",
        "x86_64": "4658c6f1214f355c59f7fe715a92823643b9819e787d850a826580db241aeb54",
        "riscv64": "9532aa51b3efbb98ee30429dd773d8eb8252eadf4b0f0129c6140ad18d74cab8"
    },
    "AppPending": {
        "arm64": "4522e8cd69dad18be90c9453bad9067f337f9f03c64e911a14506fd22101b7af",
        "x86_64": "1b9333f978a3648cf8339a9bc9d2ff72b81cc2f3d04206f39e64cb4256f5cb91",
        "riscv64": "9eae1f811a9fc0504d2b9ae2c69ff07cd4290ee5db32436397e5db9a8dbc4205"
    }
}


def registration(name, prefix, isa, target, profile):
    system = "" if isa == "riscv64" else " ." + target.split("-")[0]
    sites = f"(List.range {prefix}.words.length).map (· * 4)"
    if name == "V3":
        root = "Quic.V3.Linked"
        reg = (f"(({root}.entry .{profile}).toNat, ({root}.sites .{profile}).map (fun s => "
               "(s.pc, s.prefixBytes.map UInt8.toNat, s.op.map UInt8.toNat, s.next.map UInt8.toNat)), "
               f"({root}.tail .{profile}).map UInt8.toNat)")
        return f"({root}.image .{profile})", f"({root}.offsets .{profile})", reg
    if name in POSITIONS:
        if isa != "arm64":
            sites = f"{prefix}.offsets"
        return f"({prefix}.contract{system}).image", sites, "([] : List Nat)"
    if name == "AppPending":
        model = prefix.replace("Quic.", "Quic.Expected.")
        sites = sites.replace(prefix, model) if isa == "arm64" else f"{prefix}.sites"
        root = "Quic.Expected.AppPending.Baseline"
        return (f"({model}.registered{system}).image", sites,
                f"(({root}.linkedEntry .{profile}).toNat, ({root}.linkedCalls .{profile}).map BitVec.toNat)")
    root = f"Quic.{name}.Registered"
    if name == "CrxTouches":
        if isa != "arm64":
            sites = f"{prefix}.sites"
        reg = (f"(let (off, raw, ret) := {root}.edge .{profile}; "
               f"(({root}.linkedEntry .{profile}).toNat, off, raw.map UInt8.toNat, ret.map UInt8.toNat))")
        return f"({prefix}.registered{system}).image", sites, reg
    require(name == "RefStream", "unexpected packet registration")
    sites = f"{prefix}.offsets" if isa == "riscv64" else f"({root}.fetchSites .{profile}).map Prod.fst"
    padding = f"{root}.rvFetchPadding.map UInt8.toNat" if isa == "riscv64" else "([] : List Nat)"
    reg = (f"(({root}.linkedEntry .{profile}).toNat, ({root}.incoming .{profile}).map (fun s => "
           f"(s.address.toNat, s.setup.map UInt8.toNat, s.call.map UInt8.toNat, "
           f"s.continuation.map UInt8.toNat)), {padding})")
    return f"({root}.image .{profile})", sites, reg


def extract(job, expected, prefix, isa, reader=registration):
    name = prefix.split(".")[1]
    lines = [f"import {expected}"]
    targets = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    for target, profile in targets.items():
        image, sites, reg = reader(name, prefix, isa, target, profile)
        lines.extend([f'#eval IO.FS.writeBinFile "{target}.packet" ⟨{image}.toArray⟩',
                      f'#eval IO.FS.writeFile "{target}.sites" (reprStr (({sites}), ({reg})))'])
    src = job.out / "PacketRegistration.lean"
    src.write_text("\n".join(lines) + "\n")
    job.run("lean", src)
    model = job.out / f"linux-{isa}.packet"
    for target in targets:
        require(digest(model) == digest(job.out / f"{target}.packet"), "packet image differs")
    return model, name, {t: ast.literal_eval((job.out / f"{t}.sites").read_text()) for t in targets}


def check(args, manifest, model, name, registrations):
    placements = {}
    for target, info in manifest["artifacts"].items():
        sites, *row = registrations[target]
        opts = {}
        if name in WINDOWS:
            reg = POSITIONS[name][target] if name in POSITIONS else row
            opts["window_hash"] = WINDOWS[name][args.isa]
        elif name == "CrxTouches":
            entry, off, raw, ret = row
            reg = [(entry, entry - off, raw, ret)]
        else:
            entry, calls, padding = row
            reg = [(entry, pc, raw, ret) for pc, _, raw, ret in calls]
            opts = dict(setups={pc: bytes(setup) for pc, setup, _, _ in calls}, fetch_tail=bytes(padding))
        placements[target] = measure(args.objdump, args.artifact_root / info["path"], target, model.read_bytes(),
                                     digest(model), name, sites, reg, **opts)
    return placements

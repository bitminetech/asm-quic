"""Bind packet construction, scheduling and frame-reference helpers."""
import ast

from check_close_timer_baseline import PROFILES
from check_registered_leaves import measure
from ci_modules import digest, require

# AddRef and StreamRef quantify over the entry base. Pin each instantiation here.
POSITIONS = {
    "AddRef": {
        "linux-arm64": (0x257d70, [0x258164, 0x2586a0, 0x2587c8, 0x25888c, 0x258950, 0x259170]),
        "linux-riscv64": (0x595b0, [0x5990c, 0x59de8, 0x59f34, 0x59fe6, 0x5a098, 0x5a7e4]),
        "linux-x86_64": (0x249a60, [0x249e8f, 0x24a3a7, 0x24a50c, 0x24a5ed, 0x24a6ce, 0x24af83]),
        "macos-arm64": (0x100018c90, [0x100019084, 0x1000195c0, 0x1000196e8, 0x1000197ac, 0x100019870, 0x10001a090]),
        "macos-x86_64": (0x1000198e0, [0x100019d0f, 0x10001a227, 0x10001a38c, 0x10001a46d, 0x10001a54e, 0x10001ae03]),
        "windows-arm64": (0x140022270, [0x140022664, 0x140022ba0, 0x140022cc8, 0x140022d8c, 0x140022e50, 0x140023670]),
        "windows-x86_64": (0x140024130, [0x14002455f, 0x140024a77, 0x140024bdc, 0x140024cbd, 0x140024d9e, 0x140025653]),
    },
    "StreamRef": {
        "linux-arm64": (0x258f30, [0x258b68, 0x258c80, 0x258d94]),
        "linux-riscv64": (0x5a600, [0x5a274, 0x5a374, 0x5a474]),
        "linux-x86_64": (0x24acd0, [0x24a8ed, 0x24aa16, 0x24ab48]),
        "macos-arm64": (0x100019e50, [0x100019a88, 0x100019ba0, 0x100019cb4]),
        "macos-x86_64": (0x10001ab50, [0x10001a76d, 0x10001a896, 0x10001a9c8]),
        "windows-arm64": (0x140023430, [0x140023068, 0x140023180, 0x140023294]),
        "windows-x86_64": (0x1400253a0, [0x140024fbd, 0x1400250e6, 0x140025218]),
    },
}
WINDOWS = {
    "AddRef": {
        "arm64": "274002c3485f9c27aadc4022552d0097ed204317796fa3d4589d42886450c4c2",
        "x86_64": "d4518c636212d19db5e5cda1481e0a22256c15399bd69ab7f68d043d1ef9dc56",
        "riscv64": "f4cc5a6a70ff2dd4bb588b6d88869c5b3bd71e6d153302bbc4061c3a83adf3fd"
    },
    "StreamRef": {
        "arm64": "16886acd22cc2fc233896ca678a97ebbcadc91bf57c9e6d3fa61f42fc85e9e03",
        "x86_64": "9a26a386c6a206717b7a7f6fe4cd442b31491a7cd7453b44e29cea788d634c79",
        "riscv64": "6fa01a2b9ca46fd36b31d814e367c350ec936113b7d92bc53738a0b2568f9fb0"
    },
    "AppPending": {
        "arm64": "4522e8cd69dad18be90c9453bad9067f337f9f03c64e911a14506fd22101b7af",
        "x86_64": "630d1d75963e3ef4f98254930965b879f98a16b1d3438ae38d23a052211b0b96",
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

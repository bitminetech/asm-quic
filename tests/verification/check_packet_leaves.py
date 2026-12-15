"""Bind packet construction, scheduling and frame-reference helpers."""
import ast

from check_close_timer_baseline import PROFILES
from check_registered_leaves import measure
from ci_modules import digest, require

# AddRef and StreamRef quantify over the entry base. Pin each instantiation here.
POSITIONS = {
    "AddRef": {
        "linux-arm64": (0x258110, [0x258504, 0x258a40, 0x258b68, 0x258c2c, 0x258cf0, 0x259510]),
        "linux-riscv64": (0x5ba10, [0x5bd6c, 0x5c248, 0x5c394, 0x5c446, 0x5c4f8, 0x5cc44]),
        "linux-x86_64": (0x2482e0, [0x24870f, 0x248c27, 0x248d8c, 0x248e6d, 0x248f4e, 0x249803]),
        "macos-arm64": (0x100018fc0, [0x1000193b4, 0x1000198f0, 0x100019a18, 0x100019adc, 0x100019ba0, 0x10001a3c0]),
        "macos-x86_64": (0x100019c60, [0x10001a08f, 0x10001a5a7, 0x10001a70c, 0x10001a7ed, 0x10001a8ce, 0x10001b183]),
        "windows-arm64": (0x140022270, [0x140022664, 0x140022ba0, 0x140022cc8, 0x140022d8c, 0x140022e50, 0x140023670]),
        "windows-x86_64": (0x140024130, [0x14002455f, 0x140024a77, 0x140024bdc, 0x140024cbd, 0x140024d9e, 0x140025653]),
    },
    "StreamRef": {
        "linux-arm64": (0x2592d0, [0x258f08, 0x259020, 0x259134]),
        "linux-riscv64": (0x5ca60, [0x5c6d4, 0x5c7d4, 0x5c8d4]),
        "linux-x86_64": (0x249550, [0x24916d, 0x249296, 0x2493c8]),
        "macos-arm64": (0x10001a180, [0x100019db8, 0x100019ed0, 0x100019fe4]),
        "macos-x86_64": (0x10001aed0, [0x10001aaed, 0x10001ac16, 0x10001ad48]),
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

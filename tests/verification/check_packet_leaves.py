"""Bind packet construction, scheduling and frame-reference helpers."""
import ast

from check_close_timer_baseline import PROFILES
from check_registered_leaves import measure
from ci_modules import digest, require

# AddRef and StreamRef quantify over the entry base. Pin each instantiation here.
POSITIONS = {
    "AddRef": {
        "linux-arm64": (0x257d70, [0x25814c, 0x2586d0, 0x2587d0, 0x258870, 0x258910, 0x259160]),
        "linux-riscv64": (0x595b0, [0x598de, 0x59e0a, 0x59eec, 0x59f6c, 0x59fec, 0x5a7c0]),
        "linux-x86_64": (0x249a60, [0x249e83, 0x24a3d8, 0x24a507, 0x24a5c0, 0x24a679, 0x24af45]),
        "macos-arm64": (0x100018c90, [0x10001906c, 0x1000195f0, 0x1000196f0, 0x100019790, 0x100019830, 0x10001a080]),
        "macos-x86_64": (0x1000198e0, [0x100019d03, 0x10001a258, 0x10001a387, 0x10001a440, 0x10001a4f9, 0x10001adc5]),
        "windows-arm64": (0x140022270, [0x14002264c, 0x140022bd0, 0x140022cd0, 0x140022d70, 0x140022e10, 0x140023660]),
        "windows-x86_64": (0x140024130, [0x140024553, 0x140024aa8, 0x140024bd7, 0x140024c90, 0x140024d49, 0x140025615]),
    },
    "StreamRef": {
        "linux-arm64": (0x258f60, [0x258b6c, 0x258c44, 0x258d18]),
        "linux-riscv64": (0x5a620, [0x5a246, 0x5a2ec, 0x5a392]),
        "linux-x86_64": (0x24ad40, [0x24a926, 0x24aa12, 0x24ab07]),
        "macos-arm64": (0x100019e80, [0x100019a8c, 0x100019b64, 0x100019c38]),
        "macos-x86_64": (0x10001abc0, [0x10001a7a6, 0x10001a892, 0x10001a987]),
        "windows-arm64": (0x140023460, [0x14002306c, 0x140023144, 0x140023218]),
        "windows-x86_64": (0x140025410, [0x140024ff6, 0x1400250e2, 0x1400251d7]),
    },
}
WINDOWS = {
    "AddRef": {
        "arm64": "9c5d149ff7db8d1f2cb65b971a39cfb02b8fb729d5f8ff799fac4bb1178de419",
        "x86_64": "ab919c19bc6240922243b739d9f66ccd4b38a934027de55c3d146bef3142281b",
        "riscv64": "f5e7af86cb79a9da656ce3193a496b1e642cfb3146890699dfbb6eae5fd9e4e1"
    },
    "StreamRef": {
        "arm64": "d366a9fbeea4ab368705eca26db4b46f9422a71b93be23a8a0cd21f5b17320b9",
        "x86_64": "f4b481e38ddf86786e298cd657a0923cf9e831dd03f77af89cb2f9e60b189708",
        "riscv64": "c79f16ca0771c7e54d2f799228af7d5c80db32392a65018cce8e34dbdc4232b0"
    },
    "AppPending": {
        "arm64": "baf4d0b1cb3bb71b28e93edb1aaee14c6665c7d82da2c2005348db76fd90ad28",
        "x86_64": "da3928a817a9123fc9c8138787aaea3ced659dd7304759177ab13e38318fbf5a",
        "riscv64": "85309e4f6722b2a0ff9c05c175d1670ed40987d78329a5293cfe27f7daaf5702"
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

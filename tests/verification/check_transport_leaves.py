"""Check the registered images, calls and fetch suffixes of transport helpers."""

import check_packet_leaves as packets
from check_registered_leaves import measure
from ci_modules import digest, require

# Three setup instructions, the call, and the first instruction at each return PC.
ACTION_WINDOWS = {
    "arm64": [
        ("202400a9e00315aae2030291", "f0d2ff97", "e00000b5"),
        ("e0031caae10309aa22410091", "41cfff97", "401c00b5"),
        ("e0031caae10309aa22410091", "11cfff97", "401600b5"),
        ("e0031caae10309aa22410091", "ceceff97", "e00d00b5"),
        ("e0031caae10309aa22410091", "b0ceff97", "200a00b5"),
        ("e0031caae10309aa22410091", "8fceff97", "000600b5"),
        ("800740f9e10309aa22410091", "9ccbff97", "200c00b5"),
        ("800740f9e10309aa22410091", "b6c3ff97", "200f00b5"),
        ("800740f9e10309aa22410091", "06baff97", "c00100b5"),
        ("800740f9e10309aa22410091", "41b9ff97", "000100b5"),
        ("800740f9e10309aa22410091", "33b8ff97", "e00f00b5"),
        ("800740f9e10309aa22410091", "ddb7ff97", "200500b5"),
        ("800740f9e10309aa22410091", "c6b7ff97", "400200b5"),
    ],
    "x86_64": [
        ("4889ef488d742420488d542430", "e81e49ffff", "4885c0"),
        ("4c89f7488d742440488d542450", "e8e03bffff", "4885c0"),
        ("4c89f7488d742440488d542450", "e80c3bffff", "4885c0"),
        ("4c89f7488d742440488d542450", "e8fc39ffff", "4885c0"),
        ("4c89f7488d742440488d542450", "e87f39ffff", "4885c0"),
        ("4c89f7488d742440488d542450", "e8e838ffff", "4885c0"),
        ("498b7e08488d742430488d542440", "e8962cffff", "4885c0"),
        ("498b7e08488db42400050000488d942410050000", "e8c00affff", "4885c0"),
        ("498b7e08488d742420488d542430", "e896e3feff", "4885c0"),
        ("498b7e08488d742440488d542450", "e802e1feff", "4885c0"),
        ("498b7e08488d742440488d542450", "e863ddfeff", "4885c0"),
        ("498b7e08488d742440488d542450", "e8e9dbfeff", "4885c0"),
        ("498b7e08488d742440488d542450", "e888dbfeff", "4885c0"),
    ],
    "riscv64": [
        ("4e850c011009", "ef604ffe", "19e9"),
        ("6a850c091011", "ef509fb8", "6311052e"),
        ("6a850c091011", "ef505faf", "63170524"),
        ("6a850c091011", "ef50ffa1", "631c0516"),
        ("6a850c091011", "ef503f9c", "631e0510"),
        ("6a850c091011", "ef50ff95", "45ed"),
        ("03358d000c011009", "ef401ff3", "63180514"),
        ("03358d009305015513060156", "ef300fd3", "6315051c"),
        ("03358d008c181001", "ef102faa", "1de1"),
        ("03358d000c091011", "ef106f81", "01ed"),
        ("03358d000c091011", "ef009fc4", "6317051a"),
        ("03358d000c091011", "ef00ffb1", "51e1"),
        ("03358d000c091011", "ef007fad", "15ed"),
    ],
}

# These two statements quantify over a relocated function and its caller.
POSITIONS = {
    "CheckAddr": {
        "linux-arm64": (0x259750, [0x25981c, 0x259840]),
        "linux-riscv64": (0x5acf0, [0x5ad90, 0x5adb0]),
        "linux-x86_64": (0x24b530, [0x24b5e9, 0x24b607]),
        "macos-arm64": (0x10001a670, [0x10001a73c, 0x10001a760]),
        "macos-x86_64": (0x10001b3b0, [0x10001b469, 0x10001b487]),
        "windows-arm64": (0x140023c50, [0x140023d1c, 0x140023d40]),
        "windows-x86_64": (0x140025c00, [0x140025cb9, 0x140025cd7]),
    },
    "Room": {
        "linux-arm64": (0x248300, [
                               0x254560, 0x254608, 0x25472c, 0x2547a4, 0x254828,
                               0x257344, 0x259a14, 0x25a198, 0x25a2f0, 0x25a34c]),
        "linux-riscv64": (0x4c260, [
                               0x5666a, 0x566ec, 0x567d8, 0x56830, 0x56894,
                               0x58c6e, 0x5af22, 0x5b5a6, 0x5b6d0, 0x5b718]),
        "linux-x86_64": (0x239c30, [
                               0x245fb6, 0x24606e, 0x24619a, 0x246217, 0x2462ae,
                               0x249065, 0x24b7b6, 0x24be31, 0x24bfad, 0x24c012]),
        "macos-arm64": (0x100009220, [
                               0x100015480, 0x100015528, 0x10001564c, 0x1000156c4, 0x100015748,
                               0x100018264, 0x10001a934, 0x10001b0b8, 0x10001b210, 0x10001b26c]),
        "macos-x86_64": (0x100009ab0, [
                               0x100015e36, 0x100015eee, 0x10001601a, 0x100016097, 0x10001612e,
                               0x100018ee5, 0x10001b636, 0x10001bcb1, 0x10001be2d, 0x10001be92]),
        "windows-arm64": (0x140012800, [
                               0x14001ea60, 0x14001eb08, 0x14001ec2c, 0x14001eca4, 0x14001ed28,
                               0x140021844, 0x140023f14, 0x140024698, 0x1400247f0, 0x14002484c]),
        "windows-x86_64": (0x140014300, [
                               0x140020686, 0x14002073e, 0x14002086a, 0x1400208e7, 0x14002097e,
                               0x140023735, 0x140025e86, 0x140026501, 0x14002667d, 0x1400266e2]),
    },
}
WINDOWS = {
    "Room": {
        "arm64": "ab1e459c7f56d357b334bc7e88143d8c071ce70b44c7afb8cf163b398ec903a2",
        "x86_64": "feabd2c924f690c93f934324c8a5d4d82774815abb167758574fe5553b7aec39",
        "riscv64": "55a4b70c47eee630a12c4a69b6a34d45282b3b2f373e5fad63f537d2363dc237"
    },
    "CheckAddr": {
        "arm64": "31a5fbeb653aade6fd4da616c438c1cc1b8ebcce9ad1b762718b7fecd7bb3b60",
        "x86_64": "0c368460123c138a3a901a4ba1d18c03dabc84156d75706732671d195c85453d",
        "riscv64": "a241557b7ad4f18be9265fb204f6cad04cb1cc870aa44cc9c0bf02e963cf8fcd"
    },
    "RxLimits": {
        "arm64": "657df5932edfe06e8fe1e0fe233b5ecd702b40a5f054fad337d9280a07b842bc",
        "x86_64": "931c32178f72747efcd76a1668d502d98a972e877f4aab31aa127cfbcb28c037",
        "riscv64": "0b619ea847b6f1207dc644fb500b5bce84e8979f8a63582c2984ec3af2543a6a"
    },
    "StreamCredit": {
        "arm64": "12c0f7cb5093f0404951835628d2f047eea68b8913b117768775e612aae28b68",
        "x86_64": "892f6118738036a362d0d67ee6fbc0e3223484fc69da2a09e5b6a4211c5381a5",
        "riscv64": "5f2224999e8d45d00e19e5588620fbd1754a2e4ffa7247a6c7b53416fb2a13ac"
    },
    "AssignIDs": {
        "arm64": "991aed327e4e71141d171fa629ad2246bc98354424226006c14bc7f8d25fe422",
        "x86_64": "e5f784fda0292d81fc7611a6ea7092efdb9d08c08d718c74c567a71f0e076f89",
        "riscv64": "ed6fb8e6640b2b16f1e4e4b84a0771cdfedc5a3b32f4abcf7135ed227285cf9d"
    }
}


def registration(name, prefix, isa, target, profile):
    system = "" if isa == "riscv64" else " ." + target.split("-")[0]
    image = f"({prefix}.registered{system}).image"
    root = f"Quic.{name}"
    if name == "ConnFindODCID":
        linked = root + ".Registered"
        return (f"({linked}.image .{profile})", f"({linked}.offsets .{profile})",
                f"let s := {linked}.inbound .{profile}; (s.entry.toNat, s.call.toNat, "
                "s.setup.map UInt8.toNat, s.opcode.map UInt8.toNat, s.successors.map UInt8.toNat)")
    if name == "Action":
        linked = root + ".Registered"
        sites = f"(List.range {linked}.armWords.length).map (· * 4)" if isa == "arm64" else f"{prefix}.offsets"
        return (image, sites, f"(({linked}.linkedEntry .{profile}).toNat, "
                f"({linked}.linkedCalls .{profile}).map BitVec.toNat)")
    if name == "Slot":
        linked = root + ".Registered"
        sites = f"({linked}.retireSites .{profile}).map Prod.fst"
        return (f"({linked}.image .{profile})", sites,
                f"(({linked}.linkedEntry .{profile}).toNat, ({linked}.incoming .{profile}).map (fun s => "
                "(s.offset, s.setup.map UInt8.toNat, s.call.map UInt8.toNat, s.continuation.map UInt8.toNat)))")
    if name in ("WakeAt", "HeapRoom"):
        image = f"({root}.Registered.image .{profile})"
    if name == "PersistentCongestion":
        claims = {"arm64": f"armClaims .{profile}", "riscv64": "rvClaims", "x86_64": f"x86Claims .{profile}"}
        image = f"({root}.Baseline.{claims[isa]}).image"
    if name in ("WakeAt", "HeapRoom", "Layout", "PersistentCongestion"):
        if isa == "x86_64":
            sites = (f"let code := {image}; "
                     "((List.range code.length).foldl (fun (acc : Nat × List Nat) _ => "
                     f"match {prefix}.decode (code.drop acc.1) with "
                     "| none => acc | some i => (acc.1 + i.len, acc.1 :: acc.2)) (0, [])).2.reverse")
        else:
            sites = f"(List.range {prefix}.words.length).map (· * 4)" if isa == "arm64" else f"{prefix}.offsets"
        if name == "PersistentCongestion":
            linked = root + ".Linked"
            padding = (f"({prefix}.fetchImage.drop ({image}).length).map UInt8.toNat"
                       if isa == "riscv64" else "([] : List Nat)")
            return (image, sites,
                    f"let s := {linked}.incoming .{profile}; (({linked}.linkedEntry .{profile}).toNat,"
                    " s.distance, s.setup.map UInt8.toNat, s.call.map UInt8.toNat,"
                    f" s.continuation.map UInt8.toNat, {padding})")
        if name != "Layout":
            linked = root + ".Registered"
            setup = "s.setup.map UInt8.toNat" if name == "HeapRoom" else "([] : List Nat)"
            padding = "([] : List Nat)"
            if isa == "riscv64":
                padding = (f"({linked}.fetchPadding .linuxRV).map UInt8.toNat" if name == "HeapRoom" else
                           f"({linked}.rvFetchImage.drop ({image}).length).map UInt8.toNat")
            return (image, sites,
                    f"(({linked}.linkedEntry .{profile}).toNat, ({linked}.incoming .{profile}).map (fun s => "
                    f"(s.offset, {setup}, s.call.map UInt8.toNat, s.continuation.map UInt8.toNat)), {padding})")
        linked = root + ".Registered"
        return (image, sites,
                f"(({linked}.linkedEntry .{profile}).toNat, ({linked}.incoming .{profile}).map (fun s => "
                "(s.offset, s.setup.map UInt8.toNat, s.call.map UInt8.toNat, s.continuation.map UInt8.toNat)))")
    if name == "RangesAdd":
        sites = f"(List.range {prefix}.words.length).map (· * 4)" if isa == "arm64" else f"{prefix}.offsets"
        linked = root + ".Registered"
        return (image, sites,
                f"(({linked}.linkedEntry .{profile}).toNat, ({linked}.linkedEdges .{profile}).map (fun s => "
                "(s.address.toNat, s.call.map UInt8.toNat, s.continuation.map UInt8.toNat)))")
    if name == "RingTidy":
        kind = {"x86_64": "x86", "arm64": "arm", "riscv64": "rv64"}[isa]
        scope = f"({root}.Registered.{kind}{system})"
        sites = f"(List.range {prefix}.words.length).map (· * 4)" if isa == "arm64" else f"{prefix}.offsets"
        linked = root + ".Linked"
        suffix = "([] : List Nat)"
        if isa == "riscv64":
            suffix = (f"let h := {prefix}.siteHigh ⟨18, by decide⟩; "
                      "[h.toNat % 256, h.toNat / 256]")
        return (f"{scope}.image", sites,
                f"(({linked}.entry .{profile}).toNat, ({linked}.incoming .{profile}).map (fun s => "
                f"(s.offset, ({linked}.callBytes .{profile} s).map UInt8.toNat, "
                f"s.continuation.map UInt8.toNat)), ({suffix}))")
    if name == "CidPut":
        model = f"({prefix}.model{system})"
        receipt = f"(Quic.CidPut.Linked.receipt .{profile})"
        return (f"{model}.image", f"({model}.ordinary 0).map BitVec.toNat",
                f"({receipt}.entry, {receipt}.calls.map (fun s => "
                f"(s.site, s.call.map UInt8.toNat, s.next.map UInt8.toNat)), "
                f"{receipt}.fetchSuffix.map UInt8.toNat, {receipt}.image.map UInt8.toNat)")
    if name == "StreamFind":
        return (f"({root}.fetchImage .{profile})", f"({root}.instructions .{profile}).map Prod.fst",
                f"({root}.linkedEntry .{profile}, ({root}.inbound .{profile}).map fun s => "
                "(s.address, s.instruction.map UInt8.toNat, s.resumeLoad.map UInt8.toNat))")
    if name == "CryptoUnacked":
        key = {"arm64": "arm", "riscv64": "rv", "x86_64": "x86"}[isa]
        return (image, f"{root}.{key}Sites",
                f"let s := {root}.linkedSite .{profile}; (s.entry.toNat, "
                "[(s.call.toNat, s.callBytes.map UInt8.toNat, s.continuationBytes.map UInt8.toNat)])")
    sites = f"(List.range {prefix}.words.length).map (· * 4)" if isa == "arm64" else f"{prefix}.offsets"
    if name in POSITIONS:
        return image, sites, "([] : List Nat)"
    if isa == "riscv64":
        sites = f"{prefix}.sites"
    return (image, sites,
            f"(({root}.linkedEntry .{profile}).toNat, ({root}.linkedCalls .{profile}).map BitVec.toNat)")


def extract(job, expected, prefix, isa):
    return packets.extract(job, expected, prefix, isa, registration)


def check(args, manifest, model, name, registrations):
    placements = {}
    for target, info in manifest["artifacts"].items():
        sites, *row = registrations[target]
        opts = {}
        if name == "ConnFindODCID":
            entry, pc, setup, call, successors = row
            width = 3 if args.isa == "x86_64" else 4
            reg = [(entry, pc, call, successors[:width])]
            opts = dict(setups={pc: bytes(setup)}, continuations={pc: bytes(successors)})
        elif name == "Action":
            entry, calls = row
            edges = list(zip(calls, ACTION_WINDOWS[args.isa], strict=True))
            reg = [(entry, pc, list(bytes.fromhex(raw)), list(bytes.fromhex(ret))) for pc, (_, raw, ret) in edges]
            opts["setups"] = {pc: bytes.fromhex(buf) for pc, (buf, _, _) in edges}
        elif name == "PersistentCongestion":
            entry, distance, setup, call, resume, padding = row
            pc = entry - distance
            reg = [(entry, pc, call, resume)]
            opts = dict(setups={pc: bytes(setup)}, fetch_tail=bytes(padding))
        elif name in ("Layout", "Slot", "WakeAt", "HeapRoom"):
            entry, calls, *extra = row
            width = {"arm64": 4, "riscv64": 2, "x86_64": 4}[args.isa] if name == "Slot" else None
            if name == "HeapRoom":
                width = {"arm64": 4, "riscv64": 4, "x86_64": 7}[args.isa]
            if name in ("WakeAt", "HeapRoom"):
                opts["fetch_tail"] = bytes(extra[0])
            reg = [(entry, entry + off, raw, ret[:width]) for off, _, raw, ret in calls]
            if name in ("Slot", "HeapRoom"):
                opts["continuations"] = {entry + off: bytes(ret) for off, _, _, ret in calls}
            opts["setups"] = {entry + off: bytes(buf) for off, buf, _, _ in calls if buf}
        elif name in WINDOWS:
            reg = POSITIONS[name][target] if name in POSITIONS else row
            opts["window_hash"] = WINDOWS[name][args.isa]
        else:
            entry, calls, *extra = row
            reg = [(entry, pc, raw, ret) for pc, raw, ret in calls]
            if name == "RingTidy":
                reg = [(entry, entry + off, raw, ret) for off, raw, ret in calls]
                opts["fetch_tail"] = bytes(extra[0])
            if name == "CidPut":
                padding, image = extra
                require(bytes(image) == model.read_bytes(), "CID image disagrees with linked receipt")
                opts["fetch_tail"] = bytes(padding)
        placements[target] = measure(args.objdump, args.artifact_root / info["path"], target, model.read_bytes(),
                                     digest(model), name, sites, reg, **opts)
    return placements

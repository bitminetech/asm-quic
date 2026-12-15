"""Check the registered images, calls and fetch suffixes of transport helpers."""

import check_packet_leaves as packets
from check_registered_leaves import measure
from ci_modules import digest, require

# Three setup instructions, the call, and the first instruction at each return PC.
ACTION_WINDOWS = {
    "arm64": [
        ("800740f9e10309aa22410091", "f2d2ff97", "000100b5"),
        ("800740f9e10309aa22410091", "49cfff97", "801f00b5"),
        ("800740f9e10309aa22410091", "1acfff97", "a01900b5"),
        ("800740f9e10309aa22410091", "bcceff97", "e00d00b5"),
        ("800740f9e10309aa22410091", "9dceff97", "000a00b5"),
        ("800740f9e10309aa22410091", "7bceff97", "c00500b5"),
        ("800740f9e10309aa22410091", "9ccbff97", "200c00b5"),
        ("800740f9e10309aa22410091", "b6c3ff97", "200f00b5"),
        ("800740f9e10309aa22410091", "06baff97", "c00100b5"),
        ("800740f9e10309aa22410091", "41b9ff97", "000100b5"),
        ("800740f9e10309aa22410091", "33b8ff97", "a01300b5"),
        ("800740f9e10309aa22410091", "bfb7ff97", "200500b5"),
        ("800740f9e10309aa22410091", "a8b7ff97", "400200b5"),
    ],
    "x86_64": [
        ("498b7e08488d742420488d542430", "e82349ffff", "4885c0"),
        ("498b7e08488d742440488d542450", "e8f63bffff", "4885c0"),
        ("498b7e08488d742440488d542450", "e8223bffff", "4885c0"),
        ("498b7e08488d742440488d542450", "e8e039ffff", "4885c0"),
        ("498b7e08488d742440488d542450", "e85f39ffff", "4885c0"),
        ("498b7e08488d742440488d542450", "e8c838ffff", "4885c0"),
        ("498b7e08488d742430488d542440", "e8962cffff", "4885c0"),
        ("498b7e08488db42400050000488d942410050000", "e8c00affff", "4885c0"),
        ("498b7e08488d742420488d542430", "e896e3feff", "4885c0"),
        ("498b7e08488d742440488d542450", "e802e1feff", "4885c0"),
        ("498b7e08488d742440488d542450", "e863ddfeff", "4885c0"),
        ("498b7e08488d742440488d542450", "e8bbdbfeff", "4885c0"),
        ("498b7e08488d742440488d542450", "e85adbfeff", "4885c0"),
    ],
    "riscv64": [
        ("03358d000c011009", "ef608ffe", "09ed"),
        ("03358d000c091011", "ef503fb9", "63110536"),
        ("03358d000c091011", "ef503faf", "6311052c"),
        ("03358d000c091011", "ef507f9b", "63130518"),
        ("03358d000c091011", "ef50df94", "631e0510"),
        ("03358d000c091011", "ef50bf8d", "4de5"),
        ("03358d000c011009", "ef401ff3", "63180514"),
        ("03358d009305015513060156", "ef300fd3", "6315051c"),
        ("03358d008c181001", "ef102faa", "1de1"),
        ("03358d000c091011", "ef106f81", "01ed"),
        ("03358d000c091011", "ef009fc4", "631a0520"),
        ("03358d000c091011", "ef009fab", "51e1"),
        ("03358d000c091011", "ef001fa7", "15ed"),
    ],
}

# These two statements quantify over a relocated function and its caller.
POSITIONS = {
    "CheckAddr": {
        "linux-arm64": (0x259750, [0x259834, 0x25985c]),
        "linux-riscv64": (0x5acf0, [0x5adaa, 0x5adcc]),
        "linux-x86_64": (0x24b530, [0x24b603, 0x24b623]),
        "macos-arm64": (0x10001a670, [0x10001a754, 0x10001a77c]),
        "macos-x86_64": (0x10001b3b0, [0x10001b483, 0x10001b4a3]),
        "windows-arm64": (0x140023c50, [0x140023d34, 0x140023d5c]),
        "windows-x86_64": (0x140025c00, [0x140025cd3, 0x140025cf3]),
    },
    "Room": {
        "linux-arm64": (0x248300, [
                               0x254540, 0x2545ec, 0x254774, 0x2547f0, 0x254878,
                               0x257344, 0x259a14, 0x25a198, 0x25a368, 0x25a3c4]),
        "linux-riscv64": (0x4c260, [
                               0x5665c, 0x566ec, 0x5683c, 0x568a2, 0x56914,
                               0x58c6e, 0x5af22, 0x5b5a6, 0x5b736, 0x5b77e]),
        "linux-x86_64": (0x239c30, [
                               0x245fa0, 0x24605c, 0x2461b6, 0x246237, 0x2462ce,
                               0x249065, 0x24b7b6, 0x24be31, 0x24bfdb, 0x24c040]),
        "macos-arm64": (0x100009220, [
                               0x100015460, 0x10001550c, 0x100015694, 0x100015710, 0x100015798,
                               0x100018264, 0x10001a934, 0x10001b0b8, 0x10001b288, 0x10001b2e4]),
        "macos-x86_64": (0x100009ab0, [
                               0x100015e20, 0x100015edc, 0x100016036, 0x1000160b7, 0x10001614e,
                               0x100018ee5, 0x10001b636, 0x10001bcb1, 0x10001be5b, 0x10001bec0]),
        "windows-arm64": (0x140012800, [
                               0x14001ea40, 0x14001eaec, 0x14001ec74, 0x14001ecf0, 0x14001ed78,
                               0x140021844, 0x140023f14, 0x140024698, 0x140024868, 0x1400248c4]),
        "windows-x86_64": (0x140014300, [
                               0x140020670, 0x14002072c, 0x140020886, 0x140020907, 0x14002099e,
                               0x140023735, 0x140025e86, 0x140026501, 0x1400266ab, 0x140026710]),
    },
}
WINDOWS = {
    "Room": {
        "arm64": "22e150f44850d58b564e06ca59da00e7f54f94d1acb0ee2e41109b9595cbf907",
        "x86_64": "6e82ac9469c6965a7a5a2010d01d71f41eb53f773ee88c10faa8b49f39cd8a43",
        "riscv64": "ebd8ea5e3ac9252b00bb515173010f20656790895733c46ef57ed6b68239a726"
    },
    "CheckAddr": {
        "arm64": "4d02792ad12199dc57fbf3823b46f6c55463eddad9475ba737b9da61231067ce",
        "x86_64": "6d825c4567704b2e9e2afc2dc7eeb473dd8a98685f4f99444239e0171c430ec9",
        "riscv64": "6e79dd6686899525423632867f594c7bb6363319dfffab42130535acb73c0dcb"
    },
    "RxLimits": {
        "arm64": "78449ef385765612110167a9b45511917d1a3f56f1767aab5fa7c60d54d16ad4",
        "x86_64": "bcf53ddf80486da80d2d197d8e15acd0361d4549d4d88b5292d1015f3cf01e94",
        "riscv64": "ed581c20f69fbb813e83ce6824c44526eda16c0c4097643017542310f32caed0"
    },
    "StreamCredit": {
        "arm64": "408ae07296a733ba5a2628f9886366899fcc2b60560e4f544774dc7f8d7bf196",
        "x86_64": "f33d67467ddb87b92e9f0555a37b316d42a47149c24acf2d23707195a47ac68b",
        "riscv64": "642f2ee488f42a6b34ed776719b129d3ec2acef3e30c3b5d6f0ebcb73f050c2b"
    },
    "AssignIDs": {
        "arm64": "e6922bdfc7bea201a19e87d9b12c9df189141878b70c7d48b73dd0828e526d4d",
        "x86_64": "d40251c9ae69dbc629a486f5cab14f74145505d74a8aba2a63dcaf39f8f94a11",
        "riscv64": "2196417bd51df18315037eea02898e48e22ed7911e6b75f73095ac21783dcb80"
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
            width = {"arm64": 4, "riscv64": 2, "x86_64": 5}[args.isa] if name == "Slot" else None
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

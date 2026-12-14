"""Check the linked callee and every return site for registered callers."""
import hashlib

import check_packet_leaves as packets
from check_registered_leaves import measure
from ci_modules import digest, require

CALLEES = {
    "quic_state_size": ("quic_layout", 1),
    "quic_stream_drop_rx": ("quic_heap_free", 1),
    "quic_stream_handle": ("quic_handle", 1),
    "quic_der_sig_put": ("quic_der_int_put", 2),
    "quic_der_sig_get": ("quic_der_int_get", 2),
}

# Setup bytes for quic_stream_drop and quic_on_reset_stream, in address order.
DROP_RX_SETUP = {
    "arm64": [
        "9f4200f9891a40f93f0178f2c000005489021bcbe93300f9e0031baae1830191",
        "0a2180d229010aaa29f97d92891a00f989021bcbe93300f9e0031baae1830191"
    ],
    "riscv64": [
        "233009088332090393f2021063890200b302994196f866858c18",
        "8332090393e2821093f2b2ff23385902b302994196f866858c18"
    ],
    "x86_64": [
        "48c785800000000000000048f745300001000074184889e84c29f848894424204c89ff488d742420",
        "480d080100004883e0fb488945304889e84c29f848894424204c89ff488d742420"
    ]
}

# Eight instructions of setup, the direct call and the first continuation.
DER_GET_WINDOWS = {
    "linux-arm64": "1637fc12e1df38e7d4b64ef49a4594be1d2a0e0286654036ac0b25448105c969",
    "linux-riscv64": "e6cae35cc565295d294387ccf55b516d7258d22cc4a2d493d18068fda48c9979",
    "linux-x86_64": "51b0240ada8bacd67a31289704306230db51373ea802727ba1c202dbaa3713af",
    "macos-arm64": "1637fc12e1df38e7d4b64ef49a4594be1d2a0e0286654036ac0b25448105c969",
    "macos-x86_64": "51b0240ada8bacd67a31289704306230db51373ea802727ba1c202dbaa3713af",
    "windows-arm64": "1637fc12e1df38e7d4b64ef49a4594be1d2a0e0286654036ac0b25448105c969",
    "windows-x86_64": "51b0240ada8bacd67a31289704306230db51373ea802727ba1c202dbaa3713af"
}

DER_PUT_WINDOWS = {
    "linux-arm64": "8e9f960b97e4c567fcc1d3a0cd912eb0f7e6958bf003d97c26dea8aaacff3c74",
    "linux-riscv64": "763faedd379e5b24aecfb52a371300c003b675e4151768fbf2a45c0403183424",
    "linux-x86_64": "4b69089653f86fc0446d0af485b728ae227fa23feff08a91b6ffa6f3ef6ceda4",
    "macos-arm64": "8e9f960b97e4c567fcc1d3a0cd912eb0f7e6958bf003d97c26dea8aaacff3c74",
    "macos-x86_64": "4b69089653f86fc0446d0af485b728ae227fa23feff08a91b6ffa6f3ef6ceda4",
    "windows-arm64": "b7f90542401116ca179f77ad2615d4dd371028254fad654e6fb5ada9ac628176",
    "windows-x86_64": "0739eb87e33532a44c7df561752abc8bd93410c64cbe638afd1711445346ca0f"
}


def registration(name, prefix, isa, target, profile):
    if name == "StateSize":
        root = "Quic.StateSize.Registered"
        dispatch = f"({root}.dispatch .{profile})"
        table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
        layout = "Quic.Layout.Registered"
        image = f"({root}.image .{profile})"
        executable = f"({prefix}.serialized .{target.split('-')[0]})" if isa == "arm64" else image
        return (executable, f"{root}.{table}",
                f"({dispatch}.entry.toNat, [({dispatch}.call.toNat, {dispatch}.setup.map UInt8.toNat, "
                f"{dispatch}.instruction.map UInt8.toNat, {dispatch}.continuation.map UInt8.toNat)], "
                f"({layout}.linkedEntry .{profile}).toNat, [{root}.childSite .{profile}], "
                f"({layout}.fetchImage .{profile}).map UInt8.toNat, {image}.map UInt8.toNat)")
    if name == "StreamDropRx":
        root = "Quic.StreamDropRx.Registered"
        table = f"({root}.linkMap .{profile})"
        sites = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
        os = "" if isa == "riscv64" else " ." + target.split("-")[0]
        machine = prefix.rsplit(".", 1)[1]
        return (f"({root}.fetchImage .{profile})", f"{root}.{sites}",
                f"({table}.entry.toNat, {table}.incoming.map (fun e => "
                "(e.site.toNat, e.call.map UInt8.toNat, e.next.map UInt8.toNat)), "
                f"{table}.heapEntry.toNat, [({table}.release.site - {table}.entry).toNat], "
                f"(Quic.HeapFree.{machine}.registered{os}).image.map UInt8.toNat, "
                f"{table}.release.call.map UInt8.toNat, {table}.release.next.map UInt8.toNat)")
    if name == "StreamHandle":
        root = "Quic.StreamHandle.Linked"
        return (f"({root}.image .{profile})", f"{root}.offsets .{profile}",
                f"(({root}.entry .{profile}).toNat, ({root}.incoming .{profile}).map (fun s => "
                "(s.offset, s.setup.map UInt8.toNat, s.call.map UInt8.toNat, s.continuation.map UInt8.toNat)), "
                f"({root}.calleeEntry .{profile}).toNat, [{root}.calleeCall .{profile}], "
                f"({root}.calleeImage .{profile}).map UInt8.toNat)")
    require(name in ("DerSigPut", "DerSigGet"), "unregistered caller")
    os = "" if isa == "riscv64" else " ." + target.split("-")[0]
    ns = prefix.split(".")[-1]
    if name == "DerSigGet":
        root = "Quic.DerSigGet"
        return (f"({prefix}.registered{os}).image", f"{root}.offsets{ns}",
                f"(({root}.linkedEntry .{profile}).toNat, ({root}.linkedCalls .{profile}).map BitVec.toNat, "
                f"({root}.integerEntry .{profile}).toNat, {root}.integerSites .{profile}, "
                f"(Quic.DerIntGet.{ns}.registered{os}).image.map UInt8.toNat, "
                f"(Quic.DerIntGet.linkedCalls .{profile}).map BitVec.toNat)")
    root = "Quic.DerSigPut"
    return (f"({prefix}.registered{os}).image", f"{root}.offsets{ns}",
            f"(({root}.linkedEntry .{profile}).toNat, ({root}.linkedCalls .{profile}).map BitVec.toNat, "
            f"({root}.integerEntry .{profile}).toNat, [false, true].map ({root}.nestedSite .{profile}), "
            f"(Quic.DerIntPut.{ns}.registered{os}).image.map UInt8.toNat, "
            f"({root}.integerCalls .{profile}).map BitVec.toNat)")


def extract(job, expected, prefix, isa):
    return packets.extract(job, expected, prefix, isa, registration)


def check(args, manifest, model, name, registrations):
    placements = {}
    image = model.read_bytes()
    for target, info in manifest["artifacts"].items():
        sites, entry, calls, callee, offsets, body, *extra = registrations[target]
        if name == "StateSize":
            require(extra == [list(image)], "registered state-size image differs from execution")
            require(len(calls) == len(offsets) == 1, "wrong state-size call roster")
            reg = [(entry, pc, raw, ret) for pc, _, raw, ret in calls]
            opts = dict(setups={pc: bytes(buf) for pc, buf, _, _ in calls})
        elif name == "StreamDropRx":
            reg = [(entry, pc, raw, ret) for pc, raw, ret in calls]
            spans = DROP_RX_SETUP[target.split("-")[1]]
            require(len(calls) == len(spans) and len(offsets) == 1, "wrong stream release roster")
            opts = dict(setups={pc: bytes.fromhex(buf) for (pc, _, _), buf in zip(calls, spans)})
            i = sites.index(offsets[0])
            start, resume, end = sites[i:i+3]
            require(extra == [list(image[start:resume]), list(image[resume:end])],
                    "heap release edge differs from wrapper code")
        elif name == "StreamHandle":
            reg = [(entry, entry + off, raw, ret) for off, _, raw, ret in calls]
            opts = dict(setups={entry + off: bytes(buf) for off, buf, _, _ in calls})
        else:
            reg = entry, calls
            windows = DER_GET_WINDOWS if name == "DerSigGet" else DER_PUT_WINDOWS
            opts = dict(window_hash=windows[target])
            require(extra == [[entry + off for off in offsets]], "wrong integer call coordinates")
        nested = {entry + off: callee for off in offsets}
        result = measure(args.objdump, args.artifact_root / info["path"], target, image, digest(model),
                         name, sites, reg, nested=nested, **opts)
        edges = []
        for off in offsets:
            i = sites.index(off)
            ret = sites[i+1]
            end = sites[i+2] if i+2 < len(sites) else len(image) - len(bytes.fromhex(result["fetch_padding"]))
            edges.append(dict(site=hex(entry+off), bytes=image[off:ret].hex(), continuation=hex(entry+ret),
                              continuation_bytes=image[ret:end].hex()))
        result.update(callee_entry=hex(callee), callee_sha256=hashlib.sha256(bytes(body)).hexdigest(), nested=edges)
        placements[target] = result
    return placements


def check_callee(entry, records):
    symbol, count = CALLEES[entry["function"]]
    candidates = [r for r in records if r["function"] == symbol and r["os"] == entry["os"]]
    require(len(candidates) == 1 and candidates[0]["proof"] == "equal", f"missing unique {symbol} proof")
    callee, = candidates
    for key in ("os", "isa", "boundary", "source_commit", "artifact_sha256"):
        require(entry[key] == callee[key], f"different callee at {key}")
    binding = entry["placement"]
    require(binding["callee_entry"] == callee["linked_entry"] and
            binding["callee_sha256"] == callee["image_sha256"], "wrong linked callee")
    keys = ("site", "bytes", "continuation", "continuation_bytes")
    caller = entry["function"]
    if caller == "quic_state_size" and entry["os"] == "macos":
        caller = "_" + caller
    incoming = [{k: edge[k] for k in keys} for edge in callee["placement"]["calls"]
                if edge["caller"] == caller]
    require(len(incoming) == count and incoming == binding["nested"], "callee call or continuation differs")

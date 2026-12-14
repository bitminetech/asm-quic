"""Bind the buffer helpers, transcript tail call and inherited return sites."""
import hashlib
import json

import check_packet_leaves as packets
from check_append_in_linked import disassemble
from check_close_timer_baseline_linked import ranges
from check_put16_linked import check_ranges
from check_registered_leaves import measure
from ci_modules import digest, require

WRAPPER = "quic_append_in"
LEAF = "quic_tls_append"
WINDOWS = {
    "StreamRead": {
        "arm64": "47b75ccd0a725ebc90314a93bfe56179e8c3017874826b81d59320d2895d3747",
        "x86_64": "8e92b25420b9491f3ea6608b335c01025715cf81eb6b176bc6234b7924f15f12",
        "riscv64": "7d3b422bb9f5316e4b5d1b03a7fcc0e1b7938acc3e1f7470786a2937f855f709"
    },
    "CertMessage": {
        "arm64": "671a8633810b6b7535afe2af4f8c87cc3b7981c721a634099a054aada44a2720",
        "x86_64": "a726876e0b70491840c8e74d560902abcc3c688807564734e578f88cefedef47",
        "riscv64": "54ad0c7b06928a058de5aadae08fbdf15cfed2c4eed806dccf4d67a278c164e4"
    },
    "OnVN": {
        "arm64": "e73f47a269265867d347c6d98ae07f882a60d5678494c6fa83185183e5499643",
        "x86_64": "d5e569633e8976d08468a71c80dabccdc1aecbaeb42ee4b7c08e0a61993c6558",
        "riscv64": "41b686a5cb88d2b98525b1ec6b919392c20a023b979e87fc600e5dabb34adf23"
    },
    "AppendIn": {
        "arm64": "3205058069abe9c8f843e6acf916033e208e5a88dc132c601a5e2321ed738b8f",
        "x86_64": "4f86e64f2bacad50b9bb2a910b1899f04bb306eb274b2b0df267082b127ceb77",
        "riscv64": "c39954b1e842a6f277d79218a6cc5151138a7527606ae511d3f448726741a78e"
    },
    "TlsAppend": {
        "arm64": "b7a72415ef7a865f86e9cf4864a5d5d90fa0901b4eae47740a1f7267942bc898",
        "x86_64": "7c0afe65e2d61531d6887cd0b6283a5f1272e686f3f80f81fbbabfce07969dc4",
        "riscv64": "bc6558e7a2322bf7269019c80c499ef6ada072d5bdae0a151869a242968138bd"
    }
}

# The leaf entry condition quantifies over the caller. Its second direct
# predecessor is the jump-only wrapper, whose six callers provide the return PC.
TAILS = {
    "linux-arm64": (0x251420, "88eeff17"),
    "linux-riscv64": (0x55cb0, "6fc01f80"),
    "linux-x86_64": (0x2414b0, "e9ebb7ffff"),
    "macos-arm64": (0x1000122d0, "88eeff17"),
    "macos-x86_64": (0x100012e30, "e9ebb7ffff"),
    "windows-arm64": (0x14001b580, "88eeff17"),
    "windows-x86_64": (0x14001d300, "e9ebb7ffff"),
}


def registration(name, prefix, isa, target, profile):
    os = "" if isa == "riscv64" else " ." + target.split("-")[0]
    root = f"Quic.{name}"
    offsets = f"{prefix}.offsets"
    if isa == "arm64":
        offsets = f"(List.range {prefix}.words.length).map (· * 4)"
    machine = f"({prefix}.machine{os})"
    if name == "StreamRead":
        suffix = (f"({prefix}.fetchBytes.drop 192).map BitVec.toNat" if isa == "riscv64"
                  else "([] : List Nat)")
        return (f"{machine}.image", offsets,
                f"(({root}.linkedEntry .{profile}).toNat, [({root}.linkedCall .{profile}).toNat], {suffix})")
    if name == "CertMessage":
        return (f"{machine}.image", f"{prefix}.sites" if isa == "riscv64" else offsets,
                f"(({root}.linkedEntry .{profile}).toNat, ({root}.linkedCalls .{profile}).map BitVec.toNat)")
    if name == "HeapFree":
        return (f"({prefix}.registered{os}).image", offsets if isa == "arm64" else f"{prefix}.sites",
                f"({root}.Registered.edges .{profile}).map fun s => (s.linkedEntry.toNat, s.linkedCall.toNat, "
                "s.bytes.map UInt8.toNat, s.continuation.map UInt8.toNat)")
    if name == "ConnFind":
        r = root + ".Registered"
        suffix = (f"({prefix}.fetchImage.drop ({r}.image .{profile}).length).map UInt8.toNat"
                  if isa == "riscv64" else "([] : List Nat)")
        return (f"({r}.image .{profile})", f"({r}.sites .{profile}).map Prod.fst",
                f"(({r}.linkedEntry .{profile}).toNat, ({r}.incoming .{profile}).map (fun s => "
                "(s.displacement, s.setup.map UInt8.toNat, s.call.map UInt8.toNat, "
                f"s.continuation.map UInt8.toNat)), {suffix})")
    if name == "CrxCompact":
        code = f"({root}.linkedImage .{profile})"
        if isa == "x86_64":
            offsets = f"{prefix}.rows.map Prod.fst"
        return (f"{code}.bytes", offsets, f"let s := {code}; [(s.entry.toNat, s.call.toNat, "
                "s.callBytes.map UInt8.toNat, s.resumeBytes.map UInt8.toNat)]")
    if name == "AppendIn":
        return (f"({root}.tailBytes .{profile})", "[0]",
                f"(({root}.linkedWrapper .{profile}).toNat, ({root}.incomingCalls .{profile}).map BitVec.toNat, "
                f"({root}.linkedLeaf .{profile}).toNat, ({root}.otherLeafCall .{profile}).toNat, "
                f"({prefix}.target{os}).leaf.image.map UInt8.toNat)")
    head = "[0]" if isa == "x86_64" else "[0, 4]"
    size = 4 if isa == "x86_64" else 8
    offsets = f"({head} ++ ({offsets}).map (· + {size}) : List Nat)"
    if name == "OnVN":
        return (f"({prefix}.alignedMachine{os}).image", offsets,
                f"(({root}.alignedLinkedEntry .{profile}).toNat, [({root}.linkedCall .{profile}).toNat])")
    require(name == "TlsAppend", "unregistered transcript helper")
    return (f"({prefix}.registered{os}).image", offsets,
            f"(({root}.alignedEntry .{profile}).toNat, ({root}.linkedCalls .{profile}).map BitVec.toNat)")


def extract(job, expected, prefix, isa):
    return packets.extract(job, expected, prefix, isa, registration)


def transcript(args, path, target, name, model, sites, row):
    if name == "TlsAppend":
        leaf, (direct, *inherited) = row
        wrapper, raw = TAILS[target]
        head, body = bytes.fromhex(raw), model.read_bytes()
        entry, symbol = leaf, LEAF
    else:
        wrapper, inherited, leaf, direct, image = row
        head, body = model.read_bytes(), bytes(image)
        entry, symbol = wrapper, WRAPPER
        require(TAILS[target] == (wrapper, head.hex()), "unexpected transcript tail call")
    edges, code = disassemble(args.objdump, path, args.isa, wrapper, leaf, head, body)
    require([pc for _, pc, _ in edges["wrapper"]] == inherited and
            [pc for caller, pc, _ in edges["leaf"] if caller != WRAPPER] == [direct],
            "unregistered return site")
    pcs = sorted(code)
    require([pc - entry for pc in pcs if entry <= pc < entry + model.stat().st_size] == sites,
            "wrong transcript instruction boundaries")
    data, regions, relocs, fmt, page = ranges(args.objdump, path, target, model.read_bytes(), entry, symbol=symbol)
    protected = [(wrapper, head), (leaf, body)]

    def checked_calls(key, calls):
        records, windows = [], []
        for caller, pc, raw in calls:
            i = pcs.index(pc)
            span = pcs[i-8:i+2]
            require(len(span) == 10 and all(a + len(code[a]) == b for a, b in zip(span, span[1:])),
                    "discontinuous transcript call site")
            windows.append([code[q].hex() for q in span])
            protected.append((span[0], b"".join(code[q] for q in span)))
            records.append(dict(caller=caller, site=hex(pc), bytes=raw.hex(), continuation=hex(span[-1]),
                                continuation_bytes=code[span[-1]].hex()))
        encoded = json.dumps(windows, separators=(",", ":")).encode()
        require(hashlib.sha256(encoded).hexdigest() == WINDOWS[key][args.isa], "changed transcript setup")
        return records

    parents = checked_calls("AppendIn", edges["wrapper"])
    ordinary = checked_calls("TlsAppend", [e for e in edges["leaf"] if e[0] != WRAPPER])
    check_ranges(data, regions, relocs, protected, page)
    branch = dict(caller=WRAPPER, site=hex(wrapper), bytes=head.hex(), target=hex(leaf), inherited=parents)
    placement = dict(entry=hex(entry), format=fmt, image_sha256=digest(model), retire_sites=sites)
    if name == "TlsAppend":
        return dict(placement, calls=ordinary + [branch])
    return dict(placement, calls=parents, nested=branch, leaf_sha256=hashlib.sha256(body).hexdigest())


def check(args, manifest, model, name, registrations):
    placements = {}
    for target, info in manifest["artifacts"].items():
        path = args.artifact_root / info["path"]
        sites, *row = registrations[target]
        if name in ("TlsAppend", "AppendIn"):
            placements[target] = transcript(args, path, target, name, model, sites, row)
            continue
        opts = {}
        if name in WINDOWS:
            reg = row[:2]
            opts["window_hash"] = WINDOWS[name][args.isa]
            if name == "StreamRead":
                opts["fetch_tail"] = bytes(row[2])
        elif name == "ConnFind":
            entry, calls, suffix = row
            reg = [(entry, entry + off, raw, ret) for off, _, raw, ret in calls]
            opts = dict(setups={entry + off: bytes(buf) for off, buf, _, _ in calls}, fetch_tail=bytes(suffix))
        else:
            reg, = row
        placements[target] = measure(args.objdump, path, target, model.read_bytes(), digest(model),
                                     name, sites, reg, **opts)
    return placements


def check_callee(entry, leaf):
    require(leaf["function"] == LEAF and leaf["proof"] == "equal", "unverified transcript append")
    for key in ("os", "isa", "boundary", "source_commit", "artifact_sha256"):
        require(entry[key] == leaf[key], f"different transcript callee at {key}")
    binding = entry["placement"]
    tail, = [edge for edge in leaf["placement"]["calls"] if edge["caller"] == WRAPPER]
    require(tail == binding["nested"] and tail["inherited"] == binding["calls"] and
            tail["site"] == entry["linked_entry"] and tail["target"] == leaf["linked_entry"] and
            binding["leaf_sha256"] == leaf["image_sha256"] and
            hashlib.sha256(bytes.fromhex(tail["bytes"])).hexdigest() == entry["image_sha256"],
            "transcript tail or inherited returns differ")

"""Check the linked callee and every return site for registered callers."""
import hashlib

import check_packet_leaves as packets
from check_registered_leaves import measure
from ci_modules import digest, require

CALLEES = {
    "quic_confirm": (("quic_discard_space", 1), ("quic_heap_free", 1)),
    "quic_handshake_complete": (("quic_discard_space", 1),),
    "quic_discard_space": (("quic_space", 1), ("quic_drop_space_records", 1), ("quic_heap_free", 2),
                           ("quic_set_loss_timer", 1)),
    "quic_detect_loss": (("quic_space", 1), ("quic_record_at", 1), ("quic_record_gone", 1),
                         ("quic_cc_lost", 1), ("quic_persistent_congestion", 1)),
    "quic_record_gone": (("quic_space", 1), ("quic_ref_acked", 1), ("quic_ref_lost", 1)),
    "quic_ref_lost": (("quic_space", 1), ("quic_ref_stream", 1), ("quic_stream_lost", 1)),
    "quic_ref_acked": (("quic_ref_stream", 1), ("quic_stream_acked", 1), ("quic_stream_reset_acked", 1)),
    "quic_stream_acked": (("quic_ranges_add", 2), ("quic_stream_advance", 2), ("quic_stream_lost", 1)),
    "quic_stream_advance": (("quic_heap_free", 1), ("quic_ranges_remove", 1)),
    "quic_stream_reset_local": (("quic_stream_drop", 1),),
    "quic_conn_free": (("quic_heap_free", 6), ("quic_stream_at", 1), ("quic_stream_free", 1)),
    "quic_frame_close": (("quic_v3", 1), ("quic_conn_drain", 1)),
    "quic_frame_stream": (("quic_on_stream_frame", 1),),
    "quic_on_stream_frame": (("quic_peer_stream", 1), ("quic_rx_limits", 1), ("quic_segment_add", 1)),
    "quic_ack_frame": (("quic_vput", 6),),
    "quic_on_loss_timer": (("quic_space", 4), ("quic_detect_loss", 1), ("quic_ring_tidy", 1),
                           ("quic_set_loss_timer", 2), ("quic_pto_period", 1), ("quic_crypto_unacked", 1)),
    "quic_crypto_out": (("quic_heap_alloc", 1), ("quic_tls_append", 1)),
    "quic_segment_add": (("quic_heap_alloc", 1),),
    "quic_cert_exts": (("quic_der_next", 5), ("quic_ext_understood", 1)),
    "quic_der_time": (("quic_der_digits", 1),),
    "quic_on_reset_stream": (("quic_peer_stream", 1), ("quic_rx_limits", 1), ("quic_stream_drop_rx", 1)),
    "quic_on_stop_sending": (("quic_peer_stream", 1), ("quic_stream_drop", 1)),
    "quic_on_max_stream_data": (("quic_peer_stream", 1),),
    "quic_peer_stream": (("quic_stream_find", 1), ("quic_stream_new", 1)),
    "quic_record_sent": (("quic_record_at", 1), ("quic_copy", 1),
                         ("quic_space", 1), ("quic_set_loss_timer", 1)),
    "quic_on_stream_write": (("quic_stream", 1), ("quic_heap_alloc", 1),
                             ("quic_copy", 1), ("quic_stream_reset_local", 1)),
    "quic_on_open_stream": (("quic_conn", 1), ("quic_stream_new", 1),
                            ("quic_assign_ids", 1), ("quic_action", 1)),
    "quic_stream_new": (("quic_alloc_slot", 1), ("quic_conn_index", 1), ("quic_stream_index", 1)),
    "quic_stream_free": (("quic_conn_at", 1), ("quic_heap_free", 2),
                         ("quic_stream_index", 1), ("quic_stream_at", 1)),
    "quic_stream_drop": (("quic_heap_free", 1), ("quic_stream_drop_rx", 1)),
    "quic_check_event": (("quic_check_addr", 2),),
    "quic_conn": (("quic_slot", 1),),
    "quic_stream": (("quic_slot", 1),),
    "quic_conn_deadline": (("quic_wake_at", 8),),
    "quic_on_close": (("quic_conn", 1), ("quic_conn_close", 1)),
    "quic_on_stream_reset": (("quic_stream", 1), ("quic_stream_reset_local", 1)),
    "quic_on_stream_close": (("quic_stream", 1),),
    "quic_stream_lost": (("quic_ranges_add", 1),),
    "quic_history_reserve": (("quic_heap_alloc", 1), ("quic_heap_free", 1)),
    "quic_drop_space_records": (("quic_record_at", 1), ("quic_space", 1), ("quic_ring_tidy", 1)),
    "quic_v2": ("quic_vget", 2),
    "quic_tp_write": (("quic_tp_int", 6),),
    "quic_tp_int": (("quic_vlen", 1), ("quic_vput", 3)),
    "quic_set_loss_timer": (("quic_space", 2), ("quic_pto_period", 2)),
    "quic_state_size": ("quic_layout", 1),
    "quic_stream_drop_rx": ("quic_heap_free", 1),
    "quic_stream_handle": ("quic_handle", 1),
    "quic_der_sig_put": ("quic_der_int_put", 2),
    "quic_der_sig_get": ("quic_der_int_get", 2),
}

# Setup bytes for quic_stream_drop and quic_on_reset_stream, in address order.
DROP_RX_SETUP = {
    "arm64": [
        "3f4100f92a1940f95f0178f2c0000054e00b40f92a0100cbea1300f9e1830091",
        "ca9e00f9c91a40f90a2180d229010aaa29f97d92c91a00f9e00313aa81220091"
    ],
    "riscv64": [
        "23b0020803b30203137303106309030002653383a2401ae80c08",
        "a3b07f06233cca1383320a0393e2821093f2b2ff23385a02268593058900"
    ],
    "x86_64": [
        "48c741500000000048c781800000000000000048f74130000100007416488b3c244829f948894c2410488d742410",
        "48018e6008000048898738010000488b4730480d080100004883e0fb488947304889df488d7508"
    ]
}

# Eight instructions of setup, the direct call and the first continuation.
DER_GET_WINDOWS = {
    "linux-arm64": "e5f0b1714fa2b3e92216693b84236026f53ba01ea5c6b6ebb82549da0a36955d",
    "linux-riscv64": "3c4c8a7206bbfbe0a06792c4338c8a4a7752d4c4951375044be9b8c808dfa426",
    "linux-x86_64": "6265e6c0a708d79bd49d2268744ce43e215568acd9ae891928fd5f6c46eb2e0a",
    "macos-arm64": "e5f0b1714fa2b3e92216693b84236026f53ba01ea5c6b6ebb82549da0a36955d",
    "macos-x86_64": "6265e6c0a708d79bd49d2268744ce43e215568acd9ae891928fd5f6c46eb2e0a",
    "windows-arm64": "e5f0b1714fa2b3e92216693b84236026f53ba01ea5c6b6ebb82549da0a36955d",
    "windows-x86_64": "6265e6c0a708d79bd49d2268744ce43e215568acd9ae891928fd5f6c46eb2e0a"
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


def loss_registration(prefix, isa, profile):
    root = "Quic.SetLossTimer.RFC9002"
    machine = root + "." + prefix.split(".")[-1]
    link = root + ".Artifact"
    image = f"({root}.Registered.fetchImage .{profile})"
    if isa == "arm64":
        def serialize(ns):
            return f"({ns}.words.flatMap fun w => [0,8,16,24].map fun n => UInt8.ofNat ((w >>> n).toNat))"
        sites = f"((List.range {machine}.words.length).map (· * 4))"
        body, period = serialize(machine), serialize("Quic.PTOPeriodUncapped.ARM64")
    elif isa == "riscv64":
        sites, body = f"{machine}.offsets", f"({machine}.bytes ++ [0x13,0])"
        period = "Quic.PTOPeriodUncapped.RISCV64.bytes"
    else:
        sites, body = f"{machine}.offsets", f"{machine}.image"
        period = "Quic.PTOPeriodUncapped.X86_64.byteImage"
    reg = (f"let p := Quic.PTOPeriod.Linked.Profile.{profile}; "
           f"let entry := {link}.entry p; (entry.toNat, "
           f"({link}.incoming p).map (fun s => (({link}.callPC p 0 s).toNat, "
           f"({root}.Registered.setup p s).map UInt8.toNat, s.call.map UInt8.toNat, "
           f"s.continuation.map UInt8.toNat)), ({link}.nested p).map (fun s => "
           f"(({link}.callPC p 0 s).toNat, ({link}.destination p 0 s).toNat, "
           f"s.call.map UInt8.toNat, s.continuation.map UInt8.toNat)), "
           f"(entry + {link}.calleeOffset p .space).toNat, "
           f"(entry + {link}.calleeOffset p .pto).toNat, "
           f"(Quic.Space.Registered.image .{profile}).map UInt8.toNat, "
           f"{period}.map UInt8.toNat, {body}.map UInt8.toNat)")
    return image, sites, reg


def tp_registration(prefix, isa, profile):
    root = "Quic.TPInt"
    suffix = prefix.rsplit(".", 1)[1]
    image = f"{prefix}.RegisteredTarget.body" if isa != "x86_64" else f"{prefix}.bytes"
    if isa == "arm64":
        sites = f"((List.range {prefix}.words.length).map (· * 4))"
    else:
        sites = f"({prefix}.sites.map {prefix}.Site.offset)"
    def child(leaf):
        ns = f"Quic.{leaf}.{suffix}"
        if isa == "riscv64":
            return f"({ns}.imageBytes.map UInt8.ofBitVec)"
        return ns + (".bytes" if isa == "x86_64" else ".imageBytes")
    reg = (f"let p := {root}.Linked.Profile.{profile}; let l := {root}.Linked.sites p; "
           f"(l.entry.toNat, (l.incoming.zip ({root}.Registered.setups p)).map (fun (e,s) => "
           f"(e.site.toNat, s.map UInt8.toNat, e.bytes.map UInt8.toNat, e.resumeBytes.map UInt8.toNat)), "
           f"l.nested.map (fun e => (e.site.toNat, e.dest.toNat, e.bytes.map UInt8.toNat, "
           f"e.resumeBytes.map UInt8.toNat)), l.widthEntry.toNat, l.writerEntry.toNat, "
           f"{child('Vlen')}.map UInt8.toNat, {child('Vput')}.map UInt8.toNat, {image}.map UInt8.toNat)")
    return image, sites, reg


MULTIPLE = {"TPInt": ("quic_tp_int", 6), "SetLossTimer": ("quic_set_loss_timer", 8),
            "DropSpaceRecords": ("quic_drop_space_records", 2),
            "Conn": ("quic_conn", 2), "Stream": ("quic_stream", 3),
            "ConnDeadline": ("quic_conn_deadline", 1),
            "StreamResetLocal": ("quic_stream_reset_local", 2),
            "Confirm": ("quic_confirm", 1),
            "HandshakeComplete": ("quic_handshake_complete", 2),
            "DiscardSpace": ("quic_discard_space", 4),
            "DetectLoss": ("quic_detect_loss", 2),
            "RecordGone": ("quic_record_gone", 2),
            "RefLost": ("quic_ref_lost", 1),
            "RefAcked": ("quic_ref_acked", 1),
            "StreamAcked": ("quic_stream_acked", 1),
            "StreamAdvance": ("quic_stream_advance", 2),
            "ConnFree": ("quic_conn_free", 2),
            "FrameClose": ("quic_frame_close", 1),
            "OnMaxStreamData": ("quic_on_max_stream_data", 1),
            "OnStopSending": ("quic_on_stop_sending", 1),
            "FrameStream": ("quic_frame_stream", 1),
            "OnStreamFrame": ("quic_on_stream_frame", 1),
            "TPWrite": ("quic_tp_write", 2),
            "AckFrame": ("quic_ack_frame", 1),
            "OnLossTimer": ("quic_on_loss_timer", 1),
            "CryptoOut": ("quic_crypto_out", 10),
            "SegmentAdd": ("quic_segment_add", 1),
            "CertExts": ("quic_cert_exts", 1),
            "DerTime": ("quic_der_time", 2),
            "OnResetStream": ("quic_on_reset_stream", 1),
            "PeerStream": ("quic_peer_stream", 4),
            "RecordSent": ("quic_record_sent", 1),
            "OnStreamWrite": ("quic_on_stream_write", 1),
            "OnOpenStream": ("quic_on_open_stream", 1),
            "StreamNew": ("quic_stream_new", 2),
            "StreamFree": ("quic_stream_free", 2),
            "StreamDrop": ("quic_stream_drop", 2),
            "CheckEvent": ("quic_check_event", 1),
            "OnClose": ("quic_on_close", 1),
            "OnStreamReset": ("quic_on_stream_reset", 1),
            "OnStreamClose": ("quic_on_stream_close", 1),
            "StreamLost": ("quic_stream_lost", 2),
            "HistoryReserve": ("quic_history_reserve", 1)}


def lookup_registration(name, isa, profile):
    kind = ".connection" if name == "Conn" else ".stream"
    if isa == "arm64":
        words = f"(Quic.Lookup.ARM64.words {kind})"
        image = f"({words}.flatMap fun w => [0,8,16,24].map fun n => UInt8.ofNat ((w >>> n).toNat))"
        sites = f"(List.range {words}.length).map (· * 4)"
    elif isa == "riscv64":
        image = f"((Quic.Lookup.RVBody.bytes {kind}).map UInt8.ofBitVec)"
        sites = f"(Quic.Lookup.RVBody.sites {kind}).map (fun s => s.offset)"
    else:
        image, sites = f"(Quic.Lookup.X86_64.body {kind})", "Quic.Lookup.X86_64.offsets"
    link = "Quic.Lookup.Linked"
    return image, sites, (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let k := Quic.Slot.TableKind{kind}; "
        f"let b := {link}.branch p k; let entry := ({link}.entry p k).toNat; "
        f"(entry, ({link}.image p k).map UInt8.toNat, ({link}.tail p k).map UInt8.toNat, "
        f"({link}.sites p k).map (fun e => (e.pc, e.setup.map (fun s => (s.1, s.2.map UInt8.toNat)), "
        f"e.op.map UInt8.toNat, e.next.map UInt8.toNat)), "
        f"(entry + b.off, b.dest.toNat, b.op.map UInt8.toNat, b.next.map UInt8.toNat), "
        f"(Quic.Slot.Registered.image p).map UInt8.toNat)")


def stream_cleanup_registration(name, prefix, isa, target, profile):
    root = f"Quic.{name}.Registered"
    sites = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    os = "" if isa == "riscv64" else " ." + target.split("-")[0]
    machine = prefix.rsplit(".", 1)[1]
    incoming = "m.incoming"
    if name == "Confirm":
        image = f"({root}.image .{profile})"
        edges = "m.children"
        children = (f"[(Quic.DiscardSpace.Registered.image .{profile}).map UInt8.toNat, "
                    f"(Quic.DiscardSpace.Registered.fetchImage .{profile}).map UInt8.toNat, "
                    f"(Quic.HeapFree.{machine}.registered{os}).image.map UInt8.toNat, "
                    f"({root}.fetchImage .{profile}).map UInt8.toNat]")
    elif name == "HandshakeComplete":
        image = f"({root}.image .{profile})"
        edges = "m.children"
        children = (f"[(Quic.DiscardSpace.Registered.image .{profile}).map UInt8.toNat, "
                    f"(Quic.DiscardSpace.Registered.fetchImage .{profile}).map UInt8.toNat, "
                    f"({root}.fetchImage .{profile}).map UInt8.toNat]")
    elif name == "DiscardSpace":
        image = f"({root}.image .{profile})"
        edges = "m.children"
        retirement = f"(Quic.DropSpaceRecords.Linked.retirement .{profile})"
        children = (f"[(Quic.Space.Registered.image .{profile}).map UInt8.toNat, "
                    f"{retirement}.bytes.map UInt8.toNat, {retirement}.fetchSuffix.map UInt8.toNat, "
                    f"(Quic.HeapFree.{machine}.registered{os}).image.map UInt8.toNat, "
                    f"(Quic.SetLossTimer.RFC9002.Registered.fetchImage .{profile}).map UInt8.toNat, "
                    f"({root}.fetchImage .{profile}).map UInt8.toNat]")
    elif name == "DetectLoss":
        image = f"({root}.image .{profile})"
        edges = "m.children"
        pc = {"arm64": f"armClaims .{profile}", "x86_64": f"x86Claims .{profile}", "riscv64": "rvClaims"}[isa]
        children = (f"[(Quic.Space.Registered.image .{profile}).map UInt8.toNat, "
                    f"(Quic.RecordAt.{machine}.registered{os}).image.map UInt8.toNat, "
                    f"(Quic.RecordGone.Registered.image .{profile}).map UInt8.toNat, "
                    f"Quic.CCLost.{machine}.equalRequirements.image.map UInt8.toNat, "
                    f"(Quic.PersistentCongestion.Baseline.{pc}).image.map UInt8.toNat, "
                    f"({root}.fetchImage .{profile}).map UInt8.toNat]")
    elif name == "RecordGone":
        image = f"({root}.image .{profile})"
        edges = "m.children"
        children = (f"[(Quic.Space.Registered.image .{profile}).map UInt8.toNat, "
                    f"(Quic.RefAcked.Registered.image .{profile}).map UInt8.toNat, "
                    f"(Quic.RefLost.Registered.image .{profile}).map UInt8.toNat, "
                    f"({root}.fetchImage .{profile}).map UInt8.toNat]")
    elif name == "RefLost":
        image = f"({root}.image .{profile})"
        incoming = "[(m.setup, m.caller)]"
        edges = "m.children"
        children = (f"[(Quic.Space.Registered.image .{profile}).map UInt8.toNat, "
                    f"(Quic.RefStream.Registered.image .{profile}).map UInt8.toNat, "
                    f"(Quic.StreamLost.Linked.image .{profile}).map UInt8.toNat, "
                    f"(Quic.StreamLost.Linked.tail .{profile}).map UInt8.toNat]")
    elif name == "RefAcked":
        image = f"({root}.image .{profile})"
        incoming = "[(m.setup, m.caller)]"
        edges = "m.children"
        children = (f"[(Quic.RefStream.Registered.image .{profile}).map UInt8.toNat, "
                    f"(Quic.StreamAcked.Registered.image .{profile}).map UInt8.toNat, "
                    f"(Quic.StreamResetAcked.{machine}.registered{os}).image.map UInt8.toNat]")
    elif name == "StreamAcked":
        image = f"({root}.image .{profile})"
        incoming = "[(m.setup, m.caller)]"
        edges = "m.children"
        children = (f"[(Quic.RangesAdd.{machine}.registered{os}).image.map UInt8.toNat, "
                    f"(Quic.StreamAdvance.Registered.fetchImage .{profile}).map UInt8.toNat, "
                    f"(Quic.StreamLost.Linked.image .{profile}).map UInt8.toNat, "
                    f"(Quic.StreamLost.Linked.tail .{profile}).map UInt8.toNat]")
    elif name == "StreamAdvance":
        image = f"({root}.fetchImage .{profile})"
        edges = "[(m.release, m.heapEntry), (m.remove, m.rangesEntry)]"
        children = (f"[(Quic.HeapFree.{machine}.registered{os}).image.map UInt8.toNat, "
                    f"(Quic.RangesRemove.{machine}.registered{os}).image.map UInt8.toNat]")
    elif name == "StreamDrop":
        image = f"({root}.fetchImage .{profile})"
        edges = "[(m.release, m.heapEntry), (m.receive, m.rxEntry)]"
        children = (f"[(Quic.HeapFree.{machine}.registered{os}).image.map UInt8.toNat, "
                    f"(Quic.StreamDropRx.Registered.fetchImage .{profile}).map UInt8.toNat]")
    else:
        image = f"({root}.image .{profile})"
        edges = "[(m.cleanup, m.dropEntry)]"
        children = f"[(Quic.StreamDrop.Registered.fetchImage .{profile}).map UInt8.toNat]"
    return image, f"{root}.{sites}", (
        f"let m := {root}.linkMap .{profile}; "
        f"(m.entry.toNat, {image}.map UInt8.toNat, "
        f"{incoming}.map (fun (setup, e) => (e.site.toNat, "
        "setup.map (fun (s : BitVec 64 × List UInt8) => (s.1.toNat, s.2.map UInt8.toNat)), "
        "e.call.map UInt8.toNat, e.next.map UInt8.toNat)), "
        f"{edges}.map (fun (e, dest) => "
        "(e.site.toNat, dest.toNat, e.call.map UInt8.toNat, e.next.map UInt8.toNat)), "
        f"{children})")


def stream_cleanup_edges(parent, isa, registration):
    sites, entry, body, incoming, inner, children = registration
    calls = []
    for pc, setup, raw, ret in incoming:
        require(len(setup) == 8 and all(a + len(data) == b for (a, data), (b, _) in
                zip(setup, setup[1:] + [(pc, [])])), "discontinuous stream cleanup setup")
        calls.append((pc, [b for _, data in setup for b in data], raw, ret))
    if parent == "Confirm":
        require(len(inner) == 2 and len(children) == 4, "wrong confirmation call or image count")
        discard, child_fetch, free, fetch = children
        padding = [0x13, 0] if isa == "riscv64" else []
        require(fetch == body and child_fetch == discard + padding, "wrong confirmation or discard fetch suffix")
        leaves = [(inner[0][1], discard, padding), (inner[1][1], free, [])]
        return sites, entry, calls, inner, leaves, body, b""
    if parent == "HandshakeComplete":
        require(len(inner) == 1 and len(children) == 3, "wrong handshake call or image count")
        discard, child_fetch, fetch = children
        suffix = [1, 0] if isa == "riscv64" else []
        padding = [0x13, 0] if isa == "riscv64" else []
        require(fetch == body + suffix and child_fetch == discard + padding, "wrong handshake or discard fetch suffix")
        leaves = [(inner[0][1], discard, padding)]
        return sites, entry, calls, inner, leaves, body, bytes(suffix)
    if parent == "DiscardSpace":
        require(len(inner) == 5 and len(children) == 6, "wrong discard call or image count")
        space, records, padding, free, timer, fetch = children
        suffix = [0x13, 0] if isa == "riscv64" else []
        require(fetch == body + suffix and padding == suffix, "wrong discard or retirement fetch suffix")
        lookup, drop, tx, rx, reset = [edge[1] for edge in inner]
        require(tx == rx, "discard releases use different allocators")
        leaves = [(lookup, space, suffix), (drop, records, padding), (tx, free, []), (reset, timer, [])]
        return sites, entry, calls, inner, leaves, body, bytes(suffix)
    if parent == "DetectLoss":
        require(len(inner) == 5 and len(children) == 6, "wrong loss detection call or image count")
        require(children[-1] == body, "wrong loss detection fetch image")
        padding = [[0x13, 0], [0x13, 0], [1, 0], [1, 0], [1, 0]] if isa == "riscv64" else [[]] * 5
        leaves = [(edge[1], data, tail) for edge, data, tail in zip(inner, children[:-1], padding, strict=True)]
        return sites, entry, calls, inner, leaves, body, b""
    if parent == "RecordGone":
        require(len(inner) == 3 and len(children) == 4, "wrong record retirement call or image count")
        space, ack, loss, fetch = children
        suffix = [1, 0] if isa == "riscv64" else []
        require(fetch == body + suffix, "wrong record retirement fetch image")
        leaves = [(inner[0][1], space, []), (inner[1][1], ack, []), (inner[2][1], loss, [])]
        return sites, entry, calls, inner, leaves, body, bytes(suffix)
    if parent == "RefLost":
        require(len(inner) == 3 and len(children) == 4, "wrong lost reference call or image count")
        space, lookup, lost, suffix = children
        require(suffix == ([0x13, 0] if isa == "riscv64" else []), "wrong stream loss fetch suffix")
        leaves = [(inner[0][1], space, []), (inner[1][1], lookup, []), (inner[2][1], lost, suffix)]
        return sites, entry, calls, inner, leaves, body, b""
    if parent == "StreamAcked":
        require(len(inner) == 5 and len(children) == 4, "wrong stream ACK call or image count")
        add, advance, lost, suffix = children
        require(suffix == ([0x13, 0] if isa == "riscv64" else []), "wrong stream loss fetch suffix")
        targets = [edge[1] for edge in inner]
        a, b, c = targets[0], targets[2], targets[3]
        require(targets == [a, a, b, c, b], "incorrect stream ACK call order")
        leaves = [(a, add, []), (b, advance, []), (c, lost, suffix)]
        return sites, entry, calls, inner, leaves, body, b""
    expected = len(CALLEES[MULTIPLE[parent][0]])
    require(len(inner) == len(children) == expected, "wrong stream cleanup call count")
    leaves = [(edge[1], data, []) for edge, data in zip(inner, children, strict=True)]
    return sites, entry, calls, inner, leaves, body, b""


def event_registration(prefix, isa, profile):
    root = "Quic.CheckEvent.RVBody" if isa == "riscv64" else prefix
    if isa == "arm64":
        image = f"({root}.words.flatMap fun w => [0,8,16,24].map fun n => UInt8.ofNat ((w >>> n).toNat))"
        sites = f"(List.range {root}.words.length).map (· * 4)"
    elif isa == "riscv64":
        image, sites = f"({root}.bytes.map UInt8.ofBitVec)", f"{root}.sites.map (fun s => s.offset)"
    else:
        image, sites = f"{root}.body", f"{root}.offsets"
    link = "Quic.CheckEvent.Linked"
    window = (".map (fun e => (e.pc, e.setup.map (fun s => (s.1, s.2.map UInt8.toNat)), "
              "e.op.map UInt8.toNat, e.next.map UInt8.toNat))")
    return image, sites, (
        f"let p := Quic.Put24.Contract.Profile.{profile}; "
        f"(({link}.entry p).toNat, ({link}.image p).map UInt8.toNat, "
        f"({link}.sites p){window}, ({link}.outgoing p){window}, "
        f"({link}.addressImage p).map UInt8.toNat)")


def event_edges(registration):
    sites, entry, body, incoming, outgoing, child = registration
    calls, inner = [], []
    for windows, nested in ((incoming, False), (outgoing, True)):
        for pc, setup, raw, ret in windows:
            require(len(setup) == 8 and all(a + len(data) == b for (a, data), (b, _) in
                    zip(setup, setup[1:] + [(pc, raw)], strict=True)), "discontinuous event setup")
            if nested:
                i = sites.index(pc - entry)
                require(i >= 8 and [a - entry for a, _ in setup] == sites[i-8:i] and
                        all(body[a-entry:a-entry+len(data)] == data for a, data in setup),
                        "address-check setup differs from event instructions")
                inner.append((pc, entry - 48, raw, ret))
            else:
                calls.append((pc, [b for _, data in setup for b in data], raw, ret))
    return sites, entry, calls, inner, [(entry - 48, child, [])], body, b""


def deadline_registration(prefix, isa, profile):
    ns = prefix.rsplit(".", 1)[1]
    root = "Quic.ConnDeadline." + ("RVBody" if isa == "riscv64" else ns)
    if isa == "arm64":
        image = f"({root}.words.flatMap fun w => [0,8,16,24].map fun n => UInt8.ofNat ((w >>> n).toNat))"
        sites = f"(List.range {root}.words.length).map (· * 4)"
    elif isa == "riscv64":
        image, sites = f"({root}.bytes.map UInt8.ofBitVec)", f"{root}.sites.map (fun s => s.offset)"
    else:
        image, sites = f"{root}.body", f"{root}.offsets"
    link = "Quic.ConnDeadline.Linked"
    wake = "Quic.WakeAt.Registered"
    fetch = f"{wake}.rvFetchImage" if isa == "riscv64" else f"{wake}.image p"
    return image, sites, (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let e := {link}.source p; "
        f"let entry := ({link}.entry p).toNat; "
        f"(entry, ({link}.image p).map UInt8.toNat, "
        f"(e.pc, e.setup.map (fun s => (s.1, s.2.map UInt8.toNat)), "
        f"e.op.map UInt8.toNat, e.next.map UInt8.toNat), "
        f"(List.finRange 8).map (fun j => let b := {link}.branch p j; "
        f"(entry + b.off, b.dest.toNat, b.op.map UInt8.toNat, b.next.map UInt8.toNat)), "
        f"({wake}.linkedEntry p).toNat, ({wake}.image p).map UInt8.toNat, ({fetch}).map UInt8.toNat)")


def deadline_edges(isa, registration):
    sites, entry, body, window, branches, dest, callee, fetch = registration
    pc, setup, raw, ret = window
    require(len(setup) == 8 and all(a + len(data) == b for (a, data), (b, _) in
            zip(setup, setup[1:] + [(pc, raw)], strict=True)), "discontinuous deadline setup")
    calls = [(pc, [b for _, data in setup for b in data], raw, ret)]
    suffix = [1, 0] if isa == "riscv64" else []
    require(fetch == callee + suffix, "wrong wake_at fetch suffix")
    require(all(edge[1] == dest for edge in branches), "wrong deadline callee")
    return sites, entry, calls, branches, [(dest, callee, suffix)], body, b""


def close_registration(name, prefix, isa, profile):
    ns = prefix.rsplit(".", 1)[1]
    handler = "StreamClose" if name == "OnStreamClose" else name
    root = f"Quic.{handler}." + ("RVBody" if isa == "riscv64" else ns)
    if isa == "arm64":
        image = f"({root}.words.flatMap fun w => [0,8,16,24].map fun n => UInt8.ofNat ((w >>> n).toNat))"
        sites = f"(List.range {root}.words.length).map (· * 4)"
    elif isa == "riscv64":
        image, sites = f"({root}.bytes.map UInt8.ofBitVec)", f"{root}.sites.map (fun s => s.offset)"
    else:
        image, sites = f"{root}.body", f"{root}.offsets"
    link = f"Quic.{handler}.Linked"
    if name == "OnStreamReset":
        reset = "Quic.StreamResetLocal.Registered"
        return image, sites, (
            f"let p := Quic.Put24.Contract.Profile.{profile}; let e := {link}.source p; "
            f"let entry := ({link}.entry p).toNat; "
            f"(entry, ({link}.image p).map UInt8.toNat, ([] : List Nat), "
            f"(e.pc, e.setup.map (fun s => (s.1, s.2.map UInt8.toNat)), "
            f"e.op.map UInt8.toNat, e.next.map UInt8.toNat), "
            f"[{link}.branch p, {link}.cleanup p].map (fun b => "
            f"(entry + b.off, b.dest.toNat, b.op.map UInt8.toNat, b.next.map UInt8.toNat)), "
            f"(Quic.Lookup.Linked.entry p .stream).toNat, "
            f"(Quic.Lookup.Linked.image p .stream).map UInt8.toNat, "
            f"(Quic.Lookup.Linked.tail p .stream).map UInt8.toNat, "
            f"({reset}.linkMap p).entry.toNat, ({reset}.image p).map UInt8.toNat)")
    if name == "OnClose":
        close = f"Quic.ConnClose.{ns}." + ("bytes" if isa == "riscv64" else "image")
        return image, sites, (
            f"let p := Quic.Put24.Contract.Profile.{profile}; let e := {link}.source p; "
            f"let entry := ({link}.entry p).toNat; "
            f"(entry, ({link}.image p).map UInt8.toNat, ({link}.tail p).map UInt8.toNat, "
            f"(e.pc, e.setup.map (fun s => (s.1, s.2.map UInt8.toNat)), "
            f"e.op.map UInt8.toNat, e.next.map UInt8.toNat), "
            f"[{link}.branch p, {link}.transition p].map (fun b => "
            f"(entry + b.off, b.dest.toNat, b.op.map UInt8.toNat, b.next.map UInt8.toNat)), "
            f"(Quic.Lookup.Linked.entry p .connection).toNat, "
            f"(Quic.Lookup.Linked.image p .connection).map UInt8.toNat, "
            f"(Quic.Lookup.Linked.tail p .connection).map UInt8.toNat, "
            f"(Quic.ConnClose.Linked.combinedSites ({link}.profile p)).close.toNat, "
            f"{close}.map UInt8.toNat)")
    return image, sites, (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let b := {link}.branch p; "
        f"let entry := ({link}.entry p).toNat; "
        f"(entry, ({link}.image p).map UInt8.toNat, ({link}.tail p).map UInt8.toNat, "
        f"[{link}.source p].map (fun e => (e.pc, e.setup.map (fun s => (s.1, s.2.map UInt8.toNat)), "
        f"e.op.map UInt8.toNat, e.next.map UInt8.toNat)), "
        f"(entry + b.off, b.dest.toNat, b.op.map UInt8.toNat, b.next.map UInt8.toNat), "
        f"(Quic.Lookup.Linked.image p .stream).map UInt8.toNat)")


def stream_loss_registration(prefix, isa, target, profile):
    ns = prefix.rsplit(".", 1)[1]
    root = "Quic.StreamLoss." + ("RVBody" if isa == "riscv64" else ns)
    if isa == "arm64":
        image = f"({root}.words.flatMap fun w => [0,8,16,24].map fun n => UInt8.ofNat ((w >>> n).toNat))"
        sites = f"(List.range {root}.words.length).map (· * 4)"
    elif isa == "riscv64":
        image, sites = f"({root}.bytes.map UInt8.ofBitVec)", f"{root}.sites.map {root}.Site.offset"
    else:
        image, sites = f"{root}.body", f"{root}.offsets"
    os = "" if isa == "riscv64" else " ." + target.split("-")[0]
    link = "Quic.StreamLost.Linked"
    return image, sites, (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let b := {link}.branch p; "
        f"let entry := ({link}.entry p).toNat; "
        f"(entry, ({link}.image p).map UInt8.toNat, ({link}.tail p).map UInt8.toNat, "
        f"({link}.sites p).map (fun e => (e.pc, e.setup.map (fun s => (s.1, s.2.map UInt8.toNat)), "
        f"e.op.map UInt8.toNat, e.next.map UInt8.toNat)), "
        f"(entry + b.off, b.dest.toNat, b.op.map UInt8.toNat, b.next.map UInt8.toNat), "
        f"(Quic.RangesAdd.{ns}.registered{os}).image.map UInt8.toNat)")


def event_handler_edges(parent, isa, registration):
    sites, entry, body, tail, window, edges, lookup, first, suffix, close, second = registration
    require(tail == [] and suffix == ([0x13, 0] if parent == "OnClose" and isa == "riscv64" else []),
            "unexpected handler or lookup fetch padding")
    require([edge[1] for edge in edges] == [lookup, close], "incorrect event handler targets")
    pc, setup, raw, ret = window
    require(len(setup) == 8 and all(a + len(data) == b for (a, data), (b, _) in
            zip(setup, setup[1:] + [(pc, raw)], strict=True)), "discontinuous event handler setup")
    calls = [(pc, [b for _, data in setup for b in data], raw, ret)]
    return sites, entry, calls, edges, [(lookup, first, suffix), (close, second, [])], body, bytes(tail)


def single_call_edges(parent, isa, registration):
    sites, entry, body, tail, windows, branch, callee = registration
    suffix = [0x13, 0] if isa == "riscv64" and parent in ("StreamLost", "Conn") else []
    if isa == "riscv64" and parent == "OnStreamClose":
        suffix = [0, 0]
    require(tail == suffix, f"wrong {parent} fetch suffix")
    calls = []
    widths = [8] * MULTIPLE[parent][1]
    if parent == "Stream" and isa != "x86_64":
        widths = [8, 7, 8]
    if isa == "x86_64":
        widths = {"Conn": [8, 7], "Stream": [8, 6, 7]}.get(parent, widths)
    for (pc, setup, raw, ret), width in zip(windows, widths, strict=True):
        require(len(setup) == width and all(a + len(data) == b for (a, data), (b, _) in
                zip(setup, setup[1:] + [(pc, raw)], strict=True)), f"discontinuous {parent} setup")
        calls.append((pc, [b for _, data in setup for b in data], raw, ret))
    return sites, entry, calls, [branch], [(branch[1], callee, [])], body, bytes(tail)


def history_registration(prefix, isa, target, profile):
    if isa == "arm64":
        image = f"({prefix}.words.flatMap fun w => [0,8,16,24].map fun n => UInt8.ofNat ((w >>> n).toNat))"
        sites = f"(List.range {prefix}.words.length).map (· * 4)"
    elif isa == "riscv64":
        image, sites = "(Quic.HistoryReserve.RVBody.bytes.map UInt8.ofBitVec)", (
            "Quic.HistoryReserve.RVBody.sites.map Quic.HistoryReserve.RVBody.Site.offset")
    else:
        image, sites = f"{prefix}.body", f"{prefix}.offsets"
    os = "" if isa == "riscv64" else " ." + target.split("-")[0]
    ns = prefix.rsplit(".", 1)[1]
    link = "Quic.HistoryReserve.Linked"
    return image, sites, (
        f"let p := {link}.Profile.{profile}; let e := {link}.incoming p; "
        f"let entry := ({link}.entry p).toNat; "
        f"(entry, ({link}.image p).map UInt8.toNat, ({link}.fetchPadding p).map UInt8.toNat, "
        f"(e.site, e.setup.map (fun s => (s.1, s.2.map UInt8.toNat)), "
        f"e.encoding.map UInt8.toNat, e.continuation.map UInt8.toNat), "
        f"({link}.nested p).map (fun s => (entry + s.offset, s.destination.toNat, "
        f"s.instruction.map UInt8.toNat, s.continuation.map UInt8.toNat)), "
        f"(Quic.HeapAlloc.{ns}.registered{os}).image.map UInt8.toNat, "
        f"(Quic.HeapFree.{ns}.registered{os}).image.map UInt8.toNat)")


def history_edges(isa, registration):
    sites, entry, body, tail, window, inner, alloc, free = registration
    require(tail == ([0, 0] if isa == "riscv64" else []) and len(inner) == 2,
            "wrong reservation fetch suffix or nested call count")
    pc, setup, raw, ret = window
    require(len(setup) == 8 and all(a + len(data) == b for (a, data), (b, _) in
            zip(setup, setup[1:] + [(pc, raw)], strict=True)), "discontinuous history setup")
    calls = [(pc, [b for _, data in setup for b in data], raw, ret)]
    leaves = [(edge[1], data, []) for edge, data in zip(inner, (alloc, free), strict=True)]
    return sites, entry, calls, inner, leaves, body, bytes(tail)


def retirement_registration(prefix, isa, profile):
    if isa == "arm64":
        image = f"({prefix}.body.flatMap fun w => [0,8,16,24].map fun n => UInt8.ofNat ((w >>> n).toNat))"
        sites = f"(List.range {prefix}.body.length).map (· * 4)"
    elif isa == "riscv64":
        image = f"({prefix}.bytes.map UInt8.ofBitVec)"
        sites = f"({prefix}.sites.map {prefix}.Site.offset)"
    else:
        image, sites = f"{prefix}.body", f"{prefix}.offsets"
    link = "Quic.DropSpaceRecords.Linked"
    return image, sites, (
        f"let p := Quic.Put24.Contract.Profile.{profile}; "
        f"(({link}.images p).map (fun x => (x.entry, x.bytes.map UInt8.toNat, x.fetchSuffix.map UInt8.toNat)), "
        f"({link}.incoming p).map (fun e => (e.site, e.setup.map (fun s => (s.1, s.2.map UInt8.toNat)), "
        f"e.encoding.map UInt8.toNat, e.continuation.map UInt8.toNat)))")


def retirement_edges(isa, registration):
    sites, images, windows = registration
    (entry, body, tail), *leaves = images
    padding = [0x13, 0] if isa == "riscv64" else []
    require(len(leaves) == 3 and all(suffix == padding for _, _, suffix in images),
            "wrong retirement images or fetch padding")
    calls = []
    for pc, setup, raw, ret in windows:
        require(len(setup) == 8 and all(a + len(data) == b for (a, data), (b, _) in
                zip(setup, setup[1:] + [(pc, raw)], strict=True)), "discontinuous retirement setup")
        calls.append((pc, [b for _, data in setup for b in data], raw, ret))
    offsets = {"arm64": (80, 180, 216), "x86_64": (60, 181, 233), "riscv64": (62, 172, 210)}[isa]
    inner = []
    for offset, (dest, _, _) in zip(offsets, leaves, strict=True):
        i = sites.index(offset)
        start, resume, end = sites[i:i+3]
        inner.append((entry+start, dest, body[start:resume], body[resume:end]))
    return sites, entry, calls, inner, leaves, body, bytes(tail)


def conn_free_registration(prefix, isa, target, profile):
    root = "Quic.ConnFree.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    os = "" if isa == "riscv64" else " ." + target.split("-")[0]
    heap = f"(Quic.HeapFree.{prefix.split('.')[-1]}.registered{os}).image"
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.tls, m.history, m.ring, m.token, m.tx, m.rx, m.slot, m.stream].map edge, "
        f"[(m.heapEntry.toNat, {heap}.map UInt8.toNat, []), "
        "((Quic.StreamAt.Registered.linkedEntry p).toNat, (Quic.StreamAt.Registered.image p).map UInt8.toNat, []), "
        "((Quic.StreamFree.Registered.linkMap p).entry.toNat, "
        "(Quic.StreamFree.Registered.fetchImage p).map UInt8.toNat, ([] : List Nat))])")


def frame_close_registration(prefix, isa, target, profile):
    root = "Quic.FrameClose.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    drain = {"arm64": "Quic.ConnDrain.ARM64.image",
             "x86_64": f"(Quic.ConnDrain.X86_64.image (Quic.ConnDrain.X86_64.short ({root}.timerProfile p)))",
             "riscv64": "Quic.ConnDrain.RISCV64.bytes"}[isa]
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.decoder, m.drain].map edge, "
        "[(m.decoderEntry.toNat, (Quic.V3.Linked.image p).map UInt8.toNat, (Quic.V3.Linked.tail p).map UInt8.toNat), "
        f"(m.drainEntry.toNat, {drain}.map UInt8.toNat, [])])")


def frame_stream_registration(prefix, isa, target, profile):
    root = "Quic.FrameStream.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.receiver].map edge, "
        "[(m.receiverEntry.toNat, (Quic.OnStreamFrame.Registered.fetchImage p).map UInt8.toNat, ([] : List Nat))])")


def on_stream_frame_registration(prefix, isa, target, profile):
    root = "Quic.OnStreamFrame.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.peer, m.limits, m.segment].map edge, "
        "[(m.peerEntry.toNat, (Quic.PeerStream.Registered.fetchImage p).map UInt8.toNat, ([] : List Nat)), "
        f"((Quic.RxLimits.linkedEntry p).toNat, Quic.RxLimits.{prefix.split('.')[-1]}.image.map UInt8.toNat, ([] : List Nat)), "
        "((Quic.SegmentAdd.Registered.linkMap p).entry.toNat, "
        "(Quic.SegmentAdd.Registered.fetchImage p).map UInt8.toNat, ([] : List Nat))])")


def writer_registration(name, isa, profile):
    root = f"Quic.{name}.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    if name == "TPWrite":
        image = {"arm64": "Quic.TPInt.ARM64.RegisteredTarget.body",
                 "x86_64": "Quic.TPInt.X86_64.bytes",
                 "riscv64": "Quic.TPInt.RISCV64.RegisteredTarget.body"}[isa]
        tail, incoming = "[]", "m.incoming.map edge"
    else:
        image = {"arm64": "Quic.Vput.ARM64.imageBytes", "x86_64": "Quic.Vput.X86_64.bytes",
                 "riscv64": "Quic.Vput.RISCV64.imageBytes.map UInt8.ofBitVec"}[isa]
        tail = "[1, 0]" if isa == "riscv64" else "[]"
        incoming = "[edge m.incoming]"
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, {incoming}, "
        "m.nested.map (fun c => edge c.edge), "
        f"(m.nested.map (fun c => c.entry.toNat)).eraseDups.map (fun dest => "
        f"(dest, ({image}).map UInt8.toNat, ({tail} : List Nat))))")


def on_loss_timer_registration(prefix, isa, target, profile):
    root = "Quic.OnLossTimer.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    scope = {"arm64": "arm", "x86_64": "x86", "riscv64": "rv64"}[isa]
    system = "" if isa == "riscv64" else " ." + target.split("-")[0]
    arch = prefix.split(".")[-1]
    period = {
        "arm64": "(Quic.PTOPeriodUncapped.ARM64.words.flatMap fun w => "
                 "[0,8,16,24].map fun n => UInt8.ofNat ((w >>> n).toNat))",
        "x86_64": "Quic.PTOPeriodUncapped.X86_64.byteImage",
        "riscv64": "Quic.PTOPeriodUncapped.RISCV64.bytes",
    }[isa]
    tail = "[19, 0]" if isa == "riscv64" else "[]"
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, [edge m.incoming], "
        f"m.nested.map (fun c => (edge c.edge, c.entry.toNat, (match c.kind with "
        "| .space => 0 | .detect => 1 | .tidy => 2 | .timer => 3 | .period => 4 | .unacked => 5 : Nat))), "
        f"[((Quic.Space.Registered.image .{profile}).map UInt8.toNat, ({tail} : List Nat)), "
        "((Quic.DetectLoss.Registered.fetchImage p).map UInt8.toNat, []), "
        f"((Quic.RingTidy.Registered.{scope}{system}).image.map UInt8.toNat, {tail}), "
        f"((Quic.SetLossTimer.RFC9002.Registered.fetchImage .{profile}).map UInt8.toNat, []), "
        f"({period}.map UInt8.toNat, {tail}), "
        f"((Quic.CryptoUnacked.{arch}.registered{system}).image.map UInt8.toNat, [])])")


def timer_edges(isa, registration):
    sites, entry, body, calls, nested, images = registration
    order = (0, 1, 2, 3, 0, 4, 0, 0, 5, 3)
    require(len(images) == 6 and tuple(k for _, _, k in nested) == order,
            "incorrect timer callee sequence")
    leaves = []
    for i, (data, tail) in enumerate(images):
        addresses = {address for _, address, k in nested if k == i}
        require(len(addresses) == 1, "inconsistent timer callee address")
        leaves.append((addresses.pop(), data, tail))
    windows = [edge for edge, _, _ in nested]
    return release_edges("OnLossTimer", isa, (sites, entry, body, calls, windows, leaves))


def crypto_out_registration(prefix, isa, target, profile):
    root = "Quic.CryptoOut.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    system = "" if isa == "riscv64" else " ." + target.split("-")[0]
    arch = prefix.split(".")[-1]
    alloc = f"(Quic.HeapAlloc.{arch}.registered{system}).image"
    append = f"(Quic.TlsAppend.{arch}.registered{system}).image"
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.alloc, m.append].map edge, "
        f"[(m.allocEntry.toNat, {alloc}.map UInt8.toNat, ([] : List Nat)), "
        f"(m.appendEntry.toNat, {append}.map UInt8.toNat, ([] : List Nat))])")


def segment_add_registration(prefix, isa, target, profile):
    root = "Quic.SegmentAdd.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    system = "" if isa == "riscv64" else " ." + target.split("-")[0]
    arch = prefix.split(".")[-1]
    alloc = f"(Quic.HeapAlloc.{arch}.registered{system}).image"
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.alloc].map edge, "
        f"[(m.allocEntry.toNat, {alloc}.map UInt8.toNat, ([] : List Nat))])")


def cert_exts_registration(prefix, isa, target, profile):
    root = "Quic.CertExts.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    arch = prefix.split(".")[-1]
    system = "" if isa == "riscv64" else " ." + target.split("-")[0]
    parser = f"(Quic.DerNext.{arch}.alignedModel{system})"
    policy = f"(Quic.ExtUnderstood.{arch}.registered{system})"
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.der .wrapper, m.der .item, m.der .oid, m.der .field, m.der .octets, m.policy].map edge, "
        f"[((Quic.DerNext.linkedEntry p).toNat, {parser}.image.map UInt8.toNat, ([] : List Nat)), "
        f"((Quic.ExtUnderstood.linkedEntry p).toNat, {policy}.image.map UInt8.toNat, ([] : List Nat))])")


def der_time_registration(prefix, isa, target, profile):
    root = "Quic.DerTime.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    child = f"Quic.DerDigits.{prefix.split('.')[-1]}"
    model = f"{child}.registered" if isa == "riscv64" else f"({child}.registered .{target.split('-')[0]})"
    tail = (f"({child}.fetchBytes.drop {model}.image.length).map BitVec.toNat"
            if isa == "riscv64" else "([] : List Nat)")
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        f"[edge m.digits], [((Quic.DerDigits.linkedEntry p).toNat, {model}.image.map UInt8.toNat, {tail})])")


def reset_stream_registration(prefix, isa, target, profile):
    root = "Quic.OnResetStream.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.peer, m.limits, m.drop].map edge, "
        "[(m.peerEntry.toNat, (Quic.PeerStream.Registered.fetchImage p).map UInt8.toNat, ([] : List Nat)), "
        f"((Quic.RxLimits.linkedEntry p).toNat, Quic.RxLimits.{prefix.split('.')[-1]}.image.map UInt8.toNat, ([] : List Nat)), "
        "((Quic.StreamDropRx.Registered.linkMap p).entry.toNat, "
        "(Quic.StreamDropRx.Registered.fetchImage p).map UInt8.toNat, ([] : List Nat))])")


def stop_sending_registration(prefix, isa, target, profile):
    root = "Quic.OnStopSending.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.peer, m.drop].map edge, "
        "[(m.peerEntry.toNat, (Quic.PeerStream.Registered.fetchImage p).map UInt8.toNat, ([] : List Nat)), "
        "((Quic.StreamDrop.Registered.linkMap p).entry.toNat, "
        "(Quic.StreamDrop.Registered.fetchImage p).map UInt8.toNat, ([] : List Nat))])")


def max_stream_data_registration(prefix, isa, target, profile):
    root = "Quic.OnMaxStreamData.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.peer].map edge, "
        "[(m.peerEntry.toNat, (Quic.PeerStream.Registered.fetchImage p).map UInt8.toNat, ([] : List Nat))])")


def peer_stream_registration(prefix, isa, target, profile):
    root = "Quic.PeerStream.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.lookup, m.create].map edge, "
        "[(m.lookupEntry.toNat, (Quic.StreamFind.fetchImage p).map UInt8.toNat, ([] : List Nat)), "
        "(m.createEntry.toNat, (Quic.StreamNew.Registered.fetchImage p).map UInt8.toNat, [])])")


def record_sent_registration(prefix, isa, target, profile):
    root = "Quic.RecordSent.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    system = "" if isa == "riscv64" else " ." + target.split("-")[0]
    arch = prefix.split(".")[-1]
    record = f"(Quic.RecordAt.{arch}.registered{system}).image"
    copy = f"(Quic.Copy.{arch}.registered{system}).image"
    record_tail = "[19, 0]" if isa == "riscv64" else "([] : List Nat)"
    copy_tail = "[1, 0]" if isa == "riscv64" else "([] : List Nat)"
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.record, m.copy, m.space, m.timer].map edge, "
        f"[(m.recordEntry.toNat, {record}.map UInt8.toNat, {record_tail}), "
        f"(m.copyEntry.toNat, {copy}.map UInt8.toNat, {copy_tail}), "
        "(m.spaceEntry.toNat, (Quic.Space.Registered.image p).map UInt8.toNat, []), "
        f"(m.timerEntry.toNat, (Quic.SetLossTimer.RFC9002.Registered.fetchImage .{profile}).map UInt8.toNat, [])])")


def stream_write_registration(prefix, isa, target, profile):
    root = "Quic.OnStreamWrite.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    system = "" if isa == "riscv64" else " ." + target.split("-")[0]
    arch = prefix.split(".")[-1]
    alloc = f"(Quic.HeapAlloc.{arch}.registered{system}).image"
    copy = f"(Quic.Copy.{arch}.registered{system}).image"
    padding = "[1, 0]" if isa == "riscv64" else "[]"
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.lookup, m.alloc, m.copy, m.reset].map edge, "
        "[(m.lookupEntry.toNat, (Quic.Lookup.Linked.image p .stream).map UInt8.toNat, "
        "(Quic.Lookup.Linked.tail p .stream).map UInt8.toNat), "
        f"(m.allocEntry.toNat, {alloc}.map UInt8.toNat, []), "
        f"(m.copyEntry.toNat, {copy}.map UInt8.toNat, {padding}), "
        "(m.resetEntry.toNat, (Quic.StreamResetLocal.Registered.image p).map UInt8.toNat, [])])")


def open_stream_registration(prefix, isa, target, profile):
    root = "Quic.OnOpenStream.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    system = "" if isa == "riscv64" else " ." + target.split("-")[0]
    arch = prefix.split(".")[-1]
    assign = f"(Quic.AssignIDs.{arch}.registered{system}).image"
    action = f"(Quic.Action.{arch}.registered{system}).image"
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.conn, m.create, m.assign, m.action].map edge, "
        "[(m.connEntry.toNat, (Quic.Lookup.Linked.image p .connection).map UInt8.toNat, "
        "(Quic.Lookup.Linked.tail p .connection).map UInt8.toNat), "
        "(m.newEntry.toNat, (Quic.StreamNew.Registered.fetchImage p).map UInt8.toNat, []), "
        f"(m.assignEntry.toNat, {assign}.map UInt8.toNat, []), "
        f"(m.actionEntry.toNat, {action}.map UInt8.toNat, [])])")


def stream_new_registration(prefix, isa, target, profile):
    root = "Quic.StreamNew.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    os = "" if isa == "riscv64" else " ." + target.split("-")[0]
    alloc = f"(Quic.AllocSlot.{prefix.split('.')[-1]}.registered{os}).image"
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.alloc, m.conn, m.index].map edge, "
        f"[(m.allocEntry.toNat, {alloc}.map UInt8.toNat, []), "
        "((Quic.ConnIndex.Registered.linkedEntry p).toNat, (Quic.ConnIndex.Registered.image p).map UInt8.toNat, "
        "(Quic.ConnIndex.Registered.fetchPadding p).map UInt8.toNat), "
        "((Quic.StreamIndex.Registered.linkedEntry p).toNat, (Quic.StreamIndex.Registered.image p).map UInt8.toNat, "
        "(Quic.StreamIndex.Registered.fetchPadding p).map UInt8.toNat)])")


def stream_free_registration(prefix, isa, target, profile):
    root = "Quic.StreamFree.Registered"
    table = {"arm64": "armSites", "x86_64": "x86Sites", "riscv64": "rvSites"}[isa]
    os = "" if isa == "riscv64" else " ." + target.split("-")[0]
    heap = f"(Quic.HeapFree.{prefix.split('.')[-1]}.registered{os}).image"
    return f"({root}.fetchImage .{profile})", f"{root}.{table}", (
        f"let p := Quic.Put24.Contract.Profile.{profile}; let m := {root}.linkMap p; "
        f"let edge := fun (e : {root}.Edge) => (e.site.toNat, e.setup.map UInt8.toNat, "
        "e.call.map UInt8.toNat, e.resume.map UInt8.toNat); "
        f"(m.entry.toNat, ({root}.image p).map UInt8.toNat, m.incoming.map edge, "
        "[m.conn, m.send, m.receive, m.index, m.slot].map edge, "
        "[((Quic.ConnAt.Registered.linkedEntry p).toNat, (Quic.ConnAt.Registered.image p).map UInt8.toNat, "
        "(Quic.ConnAt.Registered.fetchPadding p).map UInt8.toNat), "
        f"(m.heapEntry.toNat, {heap}.map UInt8.toNat, []), "
        "((Quic.StreamIndex.Registered.linkedEntry p).toNat, (Quic.StreamIndex.Registered.image p).map UInt8.toNat, "
        "(Quic.StreamIndex.Registered.fetchPadding p).map UInt8.toNat), "
        "((Quic.StreamAt.Registered.linkedEntry p).toNat, (Quic.StreamAt.Registered.image p).map UInt8.toNat, [])])")


def release_edges(parent, isa, registration):
    sites, entry, body, calls, windows, leaves = registration
    nested = []
    targets = {"TPWrite": (0,) * 6, "AckFrame": (0,) * 6, "OnLossTimer": (0, 1, 2, 3, 0, 4, 0, 0, 5, 3), "CryptoOut": (0, 1), "FrameStream": (0,), "OnStreamFrame": (0, 1, 2), "SegmentAdd": (0,), "CertExts": (0, 0, 0, 0, 0, 1), "DerTime": (0,), "OnResetStream": (0, 1, 2), "OnStopSending": (0, 1), "OnMaxStreamData": (0,), "PeerStream": (0, 1), "FrameClose": (0, 1), "RecordSent": (0, 1, 2, 3), "OnStreamWrite": (0, 1, 2, 3), "OnOpenStream": (0, 1, 2, 3), "StreamNew": (0, 1, 2), "ConnFree": (0, 0, 0, 0, 0, 0, 1, 2),
               "StreamFree": (0, 1, 1, 2, 3)}[parent]
    for (pc, setup, raw, resume), index in zip(windows, targets, strict=True):
        start = pc - entry
        end = start + len(raw)
        require(setup and start - len(setup) in sites and body[start-len(setup):start] == setup,
                f"incorrect {parent} call preparation")
        # The probe timer resumes at the epilogue and covers the final return.
        ends_at_return = parent == "OnLossTimer" and pc == windows[-1][0]
        boundary = end + len(resume) == len(body) if ends_at_return else end + len(resume) in sites
        require(end in sites and boundary and body[end:end+len(resume)] == resume,
                f"incorrect {parent} continuation")
        nested.append((pc, leaves[index][0], raw, resume))
    padding = {"TPWrite": [], "AckFrame": [19, 0], "OnLossTimer": [19, 0], "CryptoOut": [0, 0], "FrameStream": [0, 0], "OnStreamFrame": [], "SegmentAdd": [0, 0], "CertExts": [19, 0], "DerTime": [], "OnResetStream": [19, 0], "OnStopSending": [1, 0], "OnMaxStreamData": [19, 0], "PeerStream": [0, 0], "FrameClose": [0, 0], "RecordSent": [0, 0], "OnStreamWrite": [0, 0], "OnOpenStream": [0, 0], "StreamNew": [19, 0],
               "ConnFree": [19, 0], "StreamFree": [1, 0]}[parent]
    return sites, entry, calls, nested, leaves, body + (padding if isa == "riscv64" else []), b""


def multiple_placement(args, target, path, model, registration, parent):
    if parent == "OnLossTimer":
        sites, entry, calls, inner, leaves, body, tail = timer_edges(args.isa, registration)
    elif parent in ("TPWrite", "AckFrame", "CryptoOut", "FrameStream", "OnStreamFrame", "SegmentAdd", "CertExts", "DerTime", "OnResetStream", "OnStopSending", "OnMaxStreamData", "PeerStream", "FrameClose", "RecordSent", "OnStreamWrite", "OnOpenStream", "StreamNew", "StreamFree", "ConnFree"):
        sites, entry, calls, inner, leaves, body, tail = release_edges(parent, args.isa, registration)
    elif parent in ("StreamLost", "Conn", "Stream", "OnStreamClose"):
        sites, entry, calls, inner, leaves, body, tail = single_call_edges(parent, args.isa, registration)
    elif parent in ("Confirm", "HandshakeComplete", "DiscardSpace", "DetectLoss", "RecordGone", "RefLost", "RefAcked", "StreamAcked", "StreamAdvance", "StreamDrop", "StreamResetLocal"):
        sites, entry, calls, inner, leaves, body, tail = stream_cleanup_edges(parent, args.isa, registration)
    elif parent == "CheckEvent":
        sites, entry, calls, inner, leaves, body, tail = event_edges(registration)
    elif parent in ("OnClose", "OnStreamReset"):
        sites, entry, calls, inner, leaves, body, tail = event_handler_edges(parent, args.isa, registration)
    elif parent == "ConnDeadline":
        sites, entry, calls, inner, leaves, body, tail = deadline_edges(args.isa, registration)
    elif parent == "HistoryReserve":
        sites, entry, calls, inner, leaves, body, tail = history_edges(args.isa, registration)
    elif parent == "DropSpaceRecords":
        sites, entry, calls, inner, leaves, body, tail = retirement_edges(args.isa, registration)
    else:
        sites, entry, calls, inner, left, right, first, second, body = registration
        leaves, tail = [(left, first, []), (right, second, [])], b""
    symbol, count = MULTIPLE[parent]
    children_spec = CALLEES[symbol]
    image = model.read_bytes()
    require(bytes(body) == image, f"{symbol} execution bytes differ")
    total = sum(n for _, n in children_spec)
    require(len(calls) == count and len(inner) == total and
            len({dest for dest, _, _ in leaves}) == len(children_spec), f"wrong {symbol} call counts")
    incoming = [(entry, pc, raw, ret) for pc, _, raw, ret in calls]
    outgoing = {pc: dest for pc, dest, _, _ in inner}
    require(len(outgoing) == total, f"duplicate {symbol} call")
    result = measure(args.objdump, path, target, image, digest(model), parent, sites, incoming,
                     setups={pc: bytes(buf) for pc, buf, _, _ in calls}, nested=outgoing,
                     fetch_tail=tail, children=[(dest, bytes(data + suffix)) for dest, data, suffix in leaves
                                                if parent in ("DropSpaceRecords", "HistoryReserve", "StreamLost",
                                                              "Conn", "Stream", "OnStreamClose", "OnClose",
                                                              "ConnDeadline", "CheckEvent", "TPWrite", "AckFrame", "OnLossTimer", "CryptoOut", "FrameStream", "OnStreamFrame", "SegmentAdd", "CertExts", "DerTime", "OnResetStream", "OnStopSending", "OnMaxStreamData", "PeerStream", "FrameClose", "RecordSent", "OnStreamWrite", "OnOpenStream", "StreamNew", "StreamFree", "ConnFree", "StreamDrop",
                                                              "StreamResetLocal", "OnStreamReset", "StreamAdvance",
                                                              "Confirm", "HandshakeComplete", "DiscardSpace", "DetectLoss", "RecordGone", "RefLost", "RefAcked", "StreamAcked")])
    children = {}
    for (name, expected), (dest, data, _) in zip(children_spec, leaves, strict=True):
        edges = []
        for pc, address, raw, after in inner:
            if address != dest:
                continue
            i = sites.index(pc - entry)
            start, resume, end = sites[i:i+3]
            if parent in ("TPWrite", "AckFrame", "OnLossTimer", "CryptoOut", "FrameStream", "OnStreamFrame", "SegmentAdd", "CertExts", "DerTime", "OnResetStream", "OnStopSending", "OnMaxStreamData", "PeerStream", "FrameClose", "RecordSent", "OnStreamWrite", "OnOpenStream"):
                # release_edges has checked the entire resume window. Each child
                # records just the first instruction in its incoming edge.
                require(resume + len(after) >= end, f"incomplete {parent} continuation")
                after = after[:end - resume]
            if parent in ("StreamNew", "ConnFree", "StreamFree"):
                end = resume + len(after)
            require(bytes(raw) == image[start:resume] and bytes(after) == image[resume:end],
                    f"incorrect nested edge or continuation for {name}")
            edges.append(dict(site=hex(pc), bytes=bytes(raw).hex(), continuation=hex(entry+resume),
                              continuation_bytes=bytes(after).hex()))
        require(len(edges) == expected, f"wrong number of {symbol} calls to {name}")
        children[name] = dict(entry=hex(dest), image_sha256=hashlib.sha256(bytes(data)).hexdigest(),
                              calls=edges)
    result["children"] = children
    return result


def check_multiple_callees(entry, records):
    spec = dict(CALLEES[entry["function"]])
    children = entry["placement"]["children"]
    require(set(children) == set(spec), "incorrect callee roster")
    for name, child in children.items():
        found = [r for r in records if r["function"] == name and r["os"] == entry["os"]]
        require(len(found) == 1 and found[0]["proof"] == "equal", f"missing unique {name} proof")
        callee, = found
        for key in ("os", "isa", "boundary", "source_commit", "artifact_sha256"):
            require(entry[key] == callee[key], f"callee differs at {key}")
        address = callee["linked_entry"]
        if name == "quic_space":
            address = hex(address)
        require(child["entry"] == address and child["image_sha256"] == callee["image_sha256"],
                f"callee implementation differs for {name}")
        incoming = []
        for edge in callee["placement"]["calls"]:
            caller = edge["caller"].removeprefix("_") if name == "quic_copy" else edge["caller"]
            if caller != entry["function"]:
                continue
            if name == "quic_slot":
                start = int(entry["linked_entry"], 16)
                setup = bytes.fromhex(edge["setup_bytes"])
                body = setup + bytes.fromhex(edge["bytes"] + edge["continuation_span"])
                require(int(edge["setup"], 16) == start and start + len(setup) == int(edge["site"], 16)
                        and hashlib.sha256(body).hexdigest() == entry["image_sha256"],
                        "slot setup and full continuation differ from the wrapper")
            if name == "quic_copy":
                pc = int(address, 16) + edge["offset"]
                incoming.append(dict(site=hex(pc), bytes=edge["bytes"],
                                     continuation=hex(pc + len(bytes.fromhex(edge["bytes"]))),
                                     continuation_bytes=edge["continuation_bytes"]))
            elif name == "quic_space":
                pc = callee["linked_entry"] + edge["offset"]
                incoming.append(dict(site=hex(pc), bytes=edge["bytes"],
                                     continuation=hex(pc + len(bytes.fromhex(edge["bytes"]))),
                                     continuation_bytes=edge["continuation"]))
            else:
                incoming.append({key: edge[key] for key in ("site", "bytes", "continuation", "continuation_bytes")})
        require(len(incoming) == spec[name] and child["calls"] == incoming, f"unmatched call edges to {name}")


def registration(name, prefix, isa, target, profile):
    if name == "FrameClose":
        return frame_close_registration(prefix, isa, target, profile)
    if name == "FrameStream":
        return frame_stream_registration(prefix, isa, target, profile)
    if name == "OnStreamFrame":
        return on_stream_frame_registration(prefix, isa, target, profile)
    if name in ("TPWrite", "AckFrame"):
        return writer_registration(name, isa, profile)
    if name == "OnLossTimer":
        return on_loss_timer_registration(prefix, isa, target, profile)
    if name == "CryptoOut":
        return crypto_out_registration(prefix, isa, target, profile)
    if name == "SegmentAdd":
        return segment_add_registration(prefix, isa, target, profile)
    if name == "CertExts":
        return cert_exts_registration(prefix, isa, target, profile)
    if name == "DerTime":
        return der_time_registration(prefix, isa, target, profile)
    if name == "OnResetStream":
        return reset_stream_registration(prefix, isa, target, profile)
    if name == "OnStopSending":
        return stop_sending_registration(prefix, isa, target, profile)
    if name == "OnMaxStreamData":
        return max_stream_data_registration(prefix, isa, target, profile)
    if name == "PeerStream":
        return peer_stream_registration(prefix, isa, target, profile)
    if name == "RecordSent":
        return record_sent_registration(prefix, isa, target, profile)
    if name == "OnStreamWrite":
        return stream_write_registration(prefix, isa, target, profile)
    if name == "OnOpenStream":
        return open_stream_registration(prefix, isa, target, profile)
    if name == "StreamNew":
        return stream_new_registration(prefix, isa, target, profile)
    if name == "ConnFree":
        return conn_free_registration(prefix, isa, target, profile)
    if name == "StreamFree":
        return stream_free_registration(prefix, isa, target, profile)
    if name in ("Conn", "Stream"):
        return lookup_registration(name, isa, profile)
    if name == "CheckEvent":
        return event_registration(prefix, isa, profile)
    if name == "ConnDeadline":
        return deadline_registration(prefix, isa, profile)
    if name in ("OnClose", "OnStreamClose", "OnStreamReset"):
        return close_registration(name, prefix, isa, profile)
    if name == "StreamLost":
        return stream_loss_registration(prefix, isa, target, profile)
    if name == "HistoryReserve":
        return history_registration(prefix, isa, target, profile)
    if name == "DropSpaceRecords":
        return retirement_registration(prefix, isa, profile)
    if name == "V2":
        ns = prefix.rsplit(".", 1)[1]
        if isa == "arm64":
            image, sites = f"{prefix}.imageBytes", f"((List.range {prefix}.words.length).map (· * 4))"
            decoder = f"Quic.Vget.{ns}.imageBytes"
        elif isa == "riscv64":
            image, sites = f"({prefix}.bytes.map UInt8.ofBitVec)", f"({prefix}.sites.map {prefix}.Site.offset)"
            decoder = f"(Quic.Vget.{ns}.imageBytes.map UInt8.ofBitVec)"
        else:
            image, sites = f"{prefix}.image", f"{prefix}.offsets"
            decoder = f"Quic.Vget.{ns}.bytes"
        return image, sites, (
            f"let l := Quic.V2.Linked.sites .{profile}; "
            f"(l.entry.toNat, l.incoming.map (fun e => (e.site.toNat, e.setup.map UInt8.toNat, "
            f"e.bytes.map UInt8.toNat, e.resumeBytes.map UInt8.toNat)), l.leaf.toNat, "
            f"l.nested.map (fun e => (e.site - l.entry).toNat), {decoder}.map UInt8.toNat, "
            f"l.nested.map (fun e => (e.dest.toNat, e.bytes.map UInt8.toNat, e.resumeBytes.map UInt8.toNat)))")
    if name == "TPInt":
        return tp_registration(prefix, isa, profile)
    if name == "SetLossTimer":
        return loss_registration(prefix, isa, profile)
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
    if name in ("Confirm", "HandshakeComplete", "DiscardSpace", "DetectLoss", "RecordGone", "RefLost", "RefAcked", "StreamAcked", "StreamAdvance", "StreamDrop", "StreamResetLocal"):
        return stream_cleanup_registration(name, prefix, isa, target, profile)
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
        if name in MULTIPLE:
            placements[target] = multiple_placement(args, target, args.artifact_root / info["path"], model,
                                                  registrations[target], name)
            continue
        sites, entry, calls, callee, offsets, body, *extra = registrations[target]
        if name == "V2":
            require(len(calls) == 5 and len(set(offsets)) == len(offsets) == 2, "wrong varint call roster")
            reg = [(entry, pc, raw, ret) for pc, _, raw, ret in calls]
            tail = bytes.fromhex("1300") if target.endswith("-riscv64") else b""
            opts = dict(setups={pc: bytes(buf) for pc, buf, _, _ in calls}, fetch_tail=tail)
            expected = []
            for off in offsets:
                i = sites.index(off)
                ret, end = sites[i+1:i+3]
                expected.append((callee, list(image[off:ret]), list(image[ret:end])))
            require(extra == [expected], "varint nested call or continuation differs")
        elif name == "StateSize":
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
    if entry["function"] in {symbol for symbol, _ in MULTIPLE.values()}:
        return check_multiple_callees(entry, records)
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

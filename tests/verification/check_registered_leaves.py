"""Check the exact registered caller sites and all leaf instruction boundaries."""
import ast
from collections import Counter
import hashlib
import json
import subprocess

import check_range_insert_linked as insert
import check_range_remove_linked as remove
from check_append_in_linked import instruction_bytes
from check_close_timer_baseline import PROFILES
from check_close_timer_baseline_linked import CALL, direct_target, ranges
from check_put16_linked import check_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS
from ci_modules import digest, require

# keys.s emits RFC 9001 constants in .text after quic_retry_tag's return.
# Pin the complete pool, including the leading return and both alignment NOPs.
RETRY_POOL = (bytes.fromhex("c3 0f1f4000 38762cf7f55934b34d179ae6a4c80cadccbb7f0a")
              + b"client inserver inquic keyquic ivquic hp"
              + bytes.fromhex("0f1f4000 be0c690b9f66575a1d766b54e368c84e 461599d35d632bf2239825bb00000000"))

NAMES = {
    "ShellClock": ("quic_shell_clock", ["run_round"] * 4 + ["make_node"] * 2 + ["step"]),
    "ShellBind": ("quic_shell_bind", ["make_node"]),
    "ShellSend": ("quic_shell_send", ["step"]),
    "ShellReceive": ("quic_shell_receive", ["run_round"] * 2),
    "ShellWait": ("quic_shell_wait", ["run_round"] * 2),
    "ShellClose": ("quic_shell_close", ["free_node"]),
    "ShellFcntl": ("quic_shell_fcntl", ["_quic_shell_bind", "_quic_shell_bind"]),
    "ShellNow": ("quic_shell_now", ["quic_shell_wait", "quic_shell_clock"]),
    "ShellNoConnreset": ("quic_shell_no_connreset", ["quic_shell_bind"]),
    "ShellWsaStart": ("quic_shell_wsa_start", ["quic_shell_bind"]),
    "Conn": ("quic_conn", ["quic_on_close", "quic_on_open_stream"]),
    "Stream": ("quic_stream", ["quic_on_stream_write", "quic_on_stream_close", "quic_on_stream_reset"]),
    "ConnDeadline": ("quic_conn_deadline", ["quic_connections"]),
    "OnClose": ("quic_on_close", ["quic_event"]),
    "OnStreamReset": ("quic_on_stream_reset", ["quic_event"]),
    "OnStreamClose": ("quic_on_stream_close", ["quic_event"]),
    "StreamLost": ("quic_stream_lost", ["quic_ref_lost", "quic_stream_acked"]),
    "HistoryReserve": ("quic_history_reserve", ["quic_datagram"]),
    "DropSpaceRecords": ("quic_drop_space_records", ["quic_discard_space", "quic_on_retry"]),
    "V3": ("quic_v3", ["quic_frames", "quic_frame_ack", "quic_frame_ack", "quic_frame_close"]),
    "V2": ("quic_v2", ["quic_frames"] * 4 + ["quic_frame_ack"]),
    "TlsHash": ("quic_tls_hash", ["quic_derive_secret", "quic_finished_mac", "quic_cv_message",
                                   "quic_message_hash", "quic_on_cv"]),
    "HandshakeKeys": ("quic_handshake_keys", ["quic_server_flight", "quic_tls_message"]),
    "AppKeys": ("quic_app_keys", ["quic_client_finish", "quic_server_flight"]),
    "OnFin": ("quic_on_fin", ["quic_tls_message"]),
    "FinMessage": ("quic_fin_message", ["quic_client_finish", "quic_server_flight"]),
    "FinishedMac": ("quic_finished_mac", ["quic_fin_message", "quic_on_fin"]),
    "MaybeKeyUpdate": ("quic_maybe_key_update", ["quic_conn_timers"]),
    "KeyUpdate": ("quic_key_update", ["quic_packet_in", "quic_maybe_key_update"]),
    "NextRxKeys": ("quic_next_rx_keys", ["quic_app_keys", "quic_key_update"]),
    "InstallKeys": ("quic_install_keys", ["quic_handshake_keys", "quic_app_keys"]),
    "InitialInstall": ("quic_initial_install", ["quic_accept", "quic_on_retry", "quic_on_dial"]),
    "Unprotect": ("quic_unprotect", ["quic_packet_open", "quic_try_open"]),
    "HpCore": ("quic_hp_mask", ["quic_seal", "quic_unprotect"]),
    "InitialDerive": ("quic_initial_derive", ["quic_initial_keys", "quic_initial_install"]),
    "DeriveKeys": ("quic_derive_keys", ["quic_initial_derive"] * 2 + ["quic_install_keys"] * 2 +
                   ["quic_next_rx_keys", "quic_key_update"]),
    "DeriveSecret": ("quic_derive_secret", ["quic_handshake_keys"] * 2 + ["quic_app_keys"] * 2),
    "ExpandLabel": ("quic_expand_label", ["quic_derive_keys"] * 3 + ["quic_initial_derive"] * 2 +
                    ["quic_derive_secret", "quic_finished_mac", "quic_handshake_keys",
                     "quic_next_rx_keys", "quic_key_update"]),
    "HkdfExtract": ("quic_hkdf_extract", ["quic_handshake_keys"] * 2),
    "SendVN": ("quic_send_vn", ["quic_on_datagram"]),
    "PeerIDOk": ("quic_peer_id_ok", ["quic_on_cert"]),
    "Random": ("quic_random", ["quic_init", "quic_on_dial", "quic_conn_new", "quic_send_vn",
                                "quic_cert_build", "quic_key_share", "quic_client_hello", "quic_server_hello"]),
    "Reseed": ("quic_reseed", ["quic_step"]),
    "MessageHash": ("quic_message_hash", ["quic_tls_message"] * 2),
    "FrameAck": ("quic_frame_ack", ["quic_frames"]),
    "OnAck": ("quic_on_ack", ["quic_frame_ack"]),
    "ConnTell": ("quic_conn_tell", ["quic_connections"]),
    "StreamTell": ("quic_stream_tell", ["quic_conn_tell"]),
    "PacketBuild": ("quic_packet_build", ["quic_datagram"]),
    "FramesOut": ("quic_frames_out", ["quic_packet_build"]),
    "AppFrames": ("quic_app_frames", ["quic_frames_out"]),
    "StreamOut": ("quic_stream_out", ["quic_app_frames"]),
    "StreamFrame": ("quic_stream_frame", ["quic_stream_out"]),
    "OnClientHello": ("quic_on_client_hello", ["quic_tls_message"]),
    "OnEE": ("quic_on_ee", ["quic_tls_message"]),
    "TPRead": ("quic_tp_read", ["quic_on_ee", "quic_on_client_hello"]),
    "TPWrite": ("quic_tp_write", ["quic_client_hello", "quic_server_flight"]),
    "TPInt": ("quic_tp_int", ["quic_tp_write"] * 6),
    "SetLossTimer": ("quic_set_loss_timer", ["quic_discard_space", "quic_record_sent", "quic_on_ack",
                     "quic_on_loss_timer", "quic_on_loss_timer", "quic_on_datagram", "quic_on_retry",
                     "quic_conn_output"]),
    "ShellInit": ("quic_shell_init", ["make_node"]),
    "ShellAddress": ("quic_shell_address", ["quic_shell_bind", "quic_shell_bind", "quic_shell_receive"]),
    "ShellSockaddr": ("quic_shell_sockaddr", ["quic_shell_bind", "quic_shell_send"]),
    "Action": ("quic_action", ["quic_on_open_stream"] + ["quic_stream_tell"] * 5 +
               ["quic_send_vn", "quic_conn_output", "quic_step", "quic_on_dial"] + ["quic_conn_tell"] * 3),
    "PersistentCongestion": ("quic_persistent_congestion", ["quic_detect_loss"]),
    "WakeAt": ("quic_wake_at", ["quic_step"] + ["quic_conn_deadline"] * 8),
    "HeapRoom": ("quic_heap_room", ["quic_conn_new"]),
    "Slot": ("quic_slot", ["quic_conn", "quic_stream"]),
    "InitialKeys": ("quic_initial_keys", ["abi_call"]),
    "StateSize": ("quic_state_size", ["abi_call"]),
    "Layout": ("quic_layout", ["quic_state_size", "quic_init"]),
    "RangesAdd": ("quic_ranges_add", ["quic_stream_acked"] * 2 + ["quic_stream_lost", "quic_on_crypto"]),
    "RingTidy": ("quic_ring_tidy", ["quic_drop_space_records", "quic_on_ack", "quic_on_loss_timer"]),
    "StreamResetLocal": ("quic_stream_reset_local", ["quic_on_stream_write", "quic_on_stream_reset"]),
    "Confirm": ("quic_confirm", ["quic_frames"]),
    "HandshakeComplete": ("quic_handshake_complete", ["quic_client_finish", "quic_tls_message"]),
    "DiscardSpace": ("quic_discard_space", ["quic_handshake_complete", "quic_confirm", "quic_packet_in",
                                           "quic_packet_finish"]),
    "AckFrame": ("quic_ack_frame", ["quic_frames_out"]),
    "OnLossTimer": ("quic_on_loss_timer", ["quic_conn_timers"]),
    "DetectLoss": ("quic_detect_loss", ["quic_on_ack", "quic_on_loss_timer"]),
    "RecordGone": ("quic_record_gone", ["quic_on_ack", "quic_detect_loss"]),
    "RefLost": ("quic_ref_lost", ["quic_record_gone"]),
    "RefAcked": ("quic_ref_acked", ["quic_record_gone"]),
    "StreamAcked": ("quic_stream_acked", ["quic_ref_acked"]),
    "StreamAdvance": ("quic_stream_advance", ["quic_stream_acked", "quic_stream_acked"]),
    "ConnFree": ("quic_conn_free", ["quic_conn_new", "quic_connections"]),
    "OnStreamWrite": ("quic_on_stream_write", ["quic_event"]),
    "RecordSent": ("quic_record_sent", ["quic_packet_finish"]),
    "FrameClose": ("quic_frame_close", ["quic_frames"]),
    "OnMaxStreamData": ("quic_on_max_stream_data", ["quic_frames"]),
    "OnStopSending": ("quic_on_stop_sending", ["quic_frames"]),
    "FrameStream": ("quic_frame_stream", ["quic_frames"]),
    "OnStreamFrame": ("quic_on_stream_frame", ["quic_frame_stream"]),
    "CryptoOut": ("quic_crypto_out", ["quic_client_hello"] + ["quic_client_finish"] * 3 +
                  ["quic_server_hello"] + ["quic_server_flight"] * 5),
    "SegmentAdd": ("quic_segment_add", ["quic_on_stream_frame"]),
    "OnResetStream": ("quic_on_reset_stream", ["quic_frames"]),
    "PeerStream": ("quic_peer_stream", ["quic_on_stream_frame", "quic_on_reset_stream", "quic_on_stop_sending", "quic_on_max_stream_data"]),
    "OnOpenStream": ("quic_on_open_stream", ["quic_event"]),
    "StreamNew": ("quic_stream_new", ["quic_on_open_stream", "quic_peer_stream"]),
    "StreamFree": ("quic_stream_free", ["quic_conn_free", "quic_stream_tell"]),
    "StreamDrop": ("quic_stream_drop", ["quic_stream_reset_local", "quic_on_stop_sending"]),
    "StreamDropRx": ("quic_stream_drop_rx", ["quic_stream_drop", "quic_on_reset_stream"]),
    "StreamHandle": ("quic_stream_handle", ["quic_stream_tell"] * 5),
    "DerSigPut": ("quic_der_sig_put", ["quic_cert_build"] * 2 + ["quic_cv_message"]),
    "StreamRead": ("quic_stream_read", ["quic_stream_frame"]),
    "CvPut": ("quic_cv_put", ["quic_cv_message", "quic_on_cv"]),
    "CertMessage": ("quic_cert_message", ["quic_client_finish", "quic_server_flight"]),
    "CrxCompact": ("quic_crx_compact", ["quic_tls_feed"]),
    "OnVN": ("quic_on_vn", ["quic_on_datagram"]),
    "ConnFindODCID": ("quic_conn_find_odcid", ["quic_on_datagram"]),
    "ConnFind": ("quic_conn_find", ["quic_on_datagram"] * 5),
    "HeapAlloc": ("quic_heap_alloc", ["quic_crypto_out", "quic_conn_new", "quic_conn_new",
                                      "quic_on_stream_write", "quic_segment_add", "quic_on_retry",
                                      "quic_on_crypto", "quic_history_reserve"]),
    "HeapFree": ("quic_heap_free", ["quic_conn_free"] * 6 + ["quic_discard_space"] * 2 +
                 ["quic_confirm", "quic_stream_free", "quic_stream_free", "quic_stream_drop",
                  "quic_stream_drop_rx", "quic_stream_advance", "quic_stream_tell", "quic_history_reserve"]),
    "CheckEvent": ("quic_check_event", ["quic_step"]),
    "CheckAddr": ("quic_check_addr", ["quic_check_event"] * 2),
    "Room": ("quic_room", ["quic_stream_tell"] * 5 + ["quic_conn_output", "quic_step"] +
             ["quic_conn_tell"] * 3),
    "CidPut": ("quic_cid_put", ["quic_on_datagram"] * 2 + ["quic_accept"] * 3 +
               ["quic_on_retry"] * 2),
    "StreamFind": ("quic_stream_find", ["quic_peer_stream"]),
    "RxLimits": ("quic_rx_limits", ["quic_on_stream_frame", "quic_on_reset_stream"]),
    "StreamCredit": ("quic_stream_credit", ["quic_stream_tell"]),
    "AssignIDs": ("quic_assign_ids", ["quic_on_open_stream", "quic_frames"]),
    "CryptoUnacked": ("quic_crypto_unacked", ["quic_on_loss_timer"]),
    "AddRef": ("quic_add_ref", ["quic_frames_out"] + ["quic_app_frames"] * 4 + ["quic_stream_frame"]),
    "StreamRef": ("quic_stream_ref", ["quic_stream_out"] * 3),
    "AppPending": ("quic_app_pending", ["quic_conn_output", "quic_frames_out"]),
    "CrxTouches": ("quic_crx_touches", ["quic_on_crypto"]),
    "RefStream": ("quic_ref_stream", ["quic_ref_acked", "quic_ref_lost"]),
    "DerSigGet": ("quic_der_sig_get", ["quic_cert_selfsig", "quic_host_verify", "quic_on_cv"]),
    "DerIntGet": ("quic_der_int_get", ["quic_der_sig_get"] * 2),
    "DerIntPut": ("quic_der_int_put", ["quic_der_sig_put"] * 2),
    "DerNext": ("quic_der_next", ["quic_cert_exts"] * 5 + ["quic_cert_check"] * 4),
    "DerTake": ("quic_der_take", ["quic_host_verify"] * 4 + ["quic_cert_check"] * 10),
    "DerWrap": ("quic_der_wrap", ["quic_cert_build"] * 11),
    "PbKey": ("quic_pb_key", ["quic_host_verify"]),
    "CertExts": ("quic_cert_exts", ["quic_cert_check"]),
    "DerTime": ("quic_der_time", ["quic_cert_check"] * 2),
    "DerDigits": ("quic_der_digits", ["quic_der_time"]),
    "CertSpki": ("quic_cert_spki", ["quic_host_verify", "quic_cert_check"]),
    "CertAlg": ("quic_cert_alg", ["quic_cert_check"]),
    "ExtUnderstood": ("quic_ext_understood", ["quic_cert_exts"]),
    "LowS": ("quic_low_s", ["quic_host_verify"]),
    "Handle": ("quic_handle", ["quic_stream_handle"]),
    "ConnHandle": ("quic_conn_handle", ["quic_stream_tell", "quic_conn_tell", "quic_conn_tell"]),
    "RangeInsert": ("quic_range_insert", ["quic_recv_pn"]),
    "RangeRemove": ("quic_range_remove", ["quic_recv_pn"]),
    "RangesRemove": ("quic_ranges_remove", ["quic_stream_advance", "quic_stream_out"]),
    "FrameNewCid": ("quic_frame_new_cid", ["quic_frames"]),
    "OnCR": ("quic_on_cr", ["quic_tls_message"]),
    "SigalgsOk": ("quic_sigalgs_ok", ["quic_on_client_hello"]),
    "AllocSlot": ("quic_alloc_slot", ["quic_conn_new", "quic_stream_new"]),
}


def registration(name, prefix, profile, os, isa):
    system = "" if isa == "riscv64" else f" .{os}"
    model = "requirements" if name == "RangeInsert" else "registered"
    image = f"({prefix}.{model}{system}).image"
    root = f"Quic.{name}.Registered"
    sites = f"({prefix}.ordinary 0).map BitVec.toNat"
    if name == "RangeInsert":
        reg = f"(({prefix}.linkedEntry{system}).toNat, {prefix}.callerSuffix.map UInt8.toNat)"
    elif name in ("RangeRemove", "RangesRemove"):
        if name == "RangeRemove":
            edges = f"[{root}.site .{profile}]"
        else:
            edges = f"[{root}.site .{profile} .advance, {root}.site .{profile} .send]"
        reg = (f"(({root}.linkedEntry .{profile}).toNat, {edges}.map fun s => "
               "(s.displacement, s.call.map UInt8.toNat, s.continuation.map UInt8.toNat))")
    elif name in ("Handle", "ConnHandle"):
        image = f"({root}.image .{profile})"
        if name == "Handle":
            sites = (f"(({root}.instructionSites .{profile} true ++ {root}.instructionSites .{profile} false)"
                     ".eraseDups.mergeSort (· ≤ ·))")
        else:
            sites = f"({root}.widths .{profile}).map Prod.fst"
        reg = (f"(({root}.linkedEntry .{profile}).toNat, ({root}.incoming .{profile}).map fun s => "
               "(s.offset, s.call.map UInt8.toNat, s.continuation.map UInt8.toNat, s.setup.map UInt8.toNat))")
    elif name in ("OnCR", "FrameNewCid"):
        image = f"({root}.fetchImage .{profile})"
        table = {"arm64": "armSites", "riscv64": "rvSites", "x86_64": "x86Sites"}[isa]
        sites = f"{root}.{table}"
        reg = (f"let m := {root}.linkMap .{profile}; "
               "m.incoming.map fun e => (m.entry.toNat, e.site.toNat, e.call.map UInt8.toNat, "
               "e.resume.map UInt8.toNat, e.setup.map UInt8.toNat)")
    elif name == "AllocSlot":
        sites = f"{prefix}.sites" if isa != "arm64" else f"(List.range {prefix}.words.length).map (· * 4)"
        reg = (f"({root}.edges .{profile}).map fun e => (e.linkedEntry.toNat, e.linkedCall.toNat, "
               "e.bytes.map UInt8.toNat, e.continuation.map UInt8.toNat)")
    else:
        if isa == "riscv64":
            sites = f"{prefix}.sites"
        reg = (f"let p := Quic.Put24.Contract.Profile.{profile}; "
               "([Quic.SigalgsOk.Caller.clientHello].map fun c => "
               "(let bytes := Quic.SigalgsOk.incoming p c; "
               "((Quic.SigalgsOk.linkedEntry p).toNat, (Quic.SigalgsOk.linkedCall p c).toNat, "
               "bytes.1.map UInt8.toNat, bytes.2.map UInt8.toNat)))")
    return image, sites, reg


def extract(job, expected, prefix, isa):
    name = prefix.split(".")[1]
    targets = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    lines = [f"import {expected}"]
    for target, profile in targets.items():
        image, sites, reg = registration(name, prefix, profile, target.split("-")[0], isa)
        lines.extend([f'#eval IO.FS.writeBinFile "{target}.leaf" ⟨{image}.toArray⟩',
                      f'#eval IO.FS.writeFile "{target}.txt" (reprStr (({sites}), ({reg})))'])
    src = job.out / "LeafRegistration.lean"
    src.write_text("\n".join(lines) + "\n")
    job.run("lean", src)
    model = job.out / f"linux-{isa}.leaf"
    for target in targets:
        require(digest(model) == digest(job.out / f"{target}.leaf"), f"image differs on {target}")
    return model, name, {k: ast.literal_eval((job.out / f"{k}.txt").read_text()) for k in targets}


def measure(objdump, path, target, image, sha, name, sites, reg, *,
            setups=None, fetch_tail=b"", window_hash=None, nested=None, continuations=None, children=()):
    isa = target.split("-")[1]
    symbol, callers = NAMES[name]
    if name in ("Layout", "StateSize", "InitialKeys", "ShellSockaddr", "ShellAddress", "ShellInit", "ShellClose", "ShellClock", "ShellWait", "ShellSend", "ShellReceive", "ShellBind") and target.startswith("macos-"):
        callers = ["_" + c for c in callers]
        if name in ("ShellInit", "StateSize", "InitialKeys", "ShellClose", "ShellClock", "ShellWait", "ShellSend", "ShellReceive", "ShellBind"):
            symbol = "_" + symbol
    if name in ("Room", "WakeAt", "Action", "CheckEvent", "Reseed") and target.startswith("macos-"):
        callers = ["_quic_step" if c == "quic_step" else c for c in callers]
    if name == "InitialDerive" and target.startswith("macos-"):
        callers = ["_quic_initial_keys", "quic_initial_install"]
    if name == "Unprotect" and target.startswith("macos-"):
        callers = ["_quic_packet_open" if c == "quic_packet_open" else c for c in callers]
    if name == "Random" and target.startswith("macos-"):
        callers = ["_quic_init" if c == "quic_init" else c for c in callers]
    if name in ("OnCR", "FrameNewCid"):
        setups = {site: bytes(setup) for _, site, _, _, setup in reg}
        reg = [(base, site, op, resume) for base, site, op, resume, _ in reg]
    setups = setups or {}
    if name in ("Handle", "ConnHandle"):
        entry, edges = reg
        setups = {entry + d: bytes(setup) for d, _, _, setup in edges}
        reg = [(entry, entry + d, op, resume) for d, op, resume, _ in edges]
    if name == "RangesRemove":
        entry, edges = reg
        reg = [(entry, entry - d, op, resume) for d, op, resume in edges]
    entry = reg[0] if window_hash else reg[0][0]
    padded = ("Unprotect", "HpCore", "InitialInstall", "OnFin", "FinishedMac", "MaybeKeyUpdate", "KeyUpdate", "NextRxKeys", "DeriveKeys", "DeriveSecret", "ExpandLabel", "HkdfExtract", "SendVN", "PeerIDOk", "Random", "MessageHash", "PacketBuild", "FramesOut", "AppFrames", "StreamOut", "StreamFrame", "OnClientHello", "OnEE", "TPRead", "AckFrame", "OnLossTimer", "CryptoOut", "OnCR", "FrameNewCid", "FrameStream", "SetLossTimer", "StateSize", "InitialKeys", "StreamDropRx", "StreamDrop", "SegmentAdd", "CertExts", "OnResetStream", "OnStopSending", "OnMaxStreamData", "PeerStream", "FrameClose", "RecordSent", "OnStreamWrite", "OnOpenStream", "StreamNew", "StreamFree", "ConnFree", "StreamAdvance", "Action", "Layout", "RangesAdd", "DerSigPut", "HeapFree", "OnVN", "StreamFind", "RxLimits", "StreamCredit", "AssignIDs", "CryptoUnacked",
              "AppPending", "SigalgsOk", "ExtUnderstood", "DerIntPut", "DerWrap", "PbKey")
    padding = 2 if isa == "riscv64" and name in padded else 0
    if isa == "riscv64" and name == "TlsHash":
        padding = 10
    size = len(image) - padding
    end = entry + size
    pool = RETRY_POOL if name == "DerNext" and isa == "x86_64" else b""
    pool_start = entry - len(pool)
    entries, calls, code = [], [], {}
    nested = nested or {}
    outgoing = {}
    label, labels = "", {}
    for line in subprocess.check_output([objdump, "-d", path], text=True).splitlines():
        if m := LABEL.fullmatch(line):
            label = m[2]
            if label == symbol:
                entries.append(int(m[1], 16))
            continue
        if not (m := INSTRUCTION.fullmatch(line)):
            continue
        pc = int(m[1], 16)
        labels[pc] = label
        raw = code[pc] = instruction_bytes(m[2].strip(), isa)
        if pool_start < pc < entry:
            # Disassembling the literal strings as instructions produces spurious jumps.
            require(label in ("quic_retry_tag", "_quic_retry_tag"), "unexpected constant pool owner")
            continue
        op, _, args = m[3].strip().partition("\t")
        if name in ("StateSize", "InitialKeys") and pc == reg[0][1]:
            # The public runner dispatches the selected API through a register.
            # Check the exact register call separately from direct-target edges.
            indirect = {"arm64": "00023fd6", "riscv64": "8292", "x86_64": "41ffd3"}[isa]
            require(label == callers[0] and raw == bytes.fromhex(indirect),
                    f"incorrect {symbol} dispatcher at {pc:#x}")
            calls.append((label, pc, raw))
            continue
        if not BRANCHES[isa].fullmatch(op):
            continue
        match = TARGET_ADDRESS.search(args)
        dest = int(match[1], 16) if match else None
        require(dest is None or not pool_start < dest < entry, "branch into RFC 9001 constants")
        if entry <= pc < end and op == CALL[isa]:
            require(pc in nested and dest == nested[pc] == direct_target(isa, pc, raw) and
                    entry <= pc + len(raw) < end and pc + len(raw) - entry in sites,
                    f"unexpected callee or return site at {pc:#x}")
            outgoing[pc] = dest
        elif entry <= pc < end:
            require(op != CALL[isa] and dest is not None and dest - entry in sites,
                    f"unexpected branch at {pc:#x}")
        elif dest is not None and entry <= dest < end:
            require(op == CALL[isa] and direct_target(isa, pc, raw) == dest == entry,
                    f"unexpected incoming branch at {pc:#x}")
            calls.append((label, pc, raw))
    require(outgoing == nested, f"missing calls from {symbol}")
    require(entries == [entry] and Counter(c for c, _, _ in calls) == Counter(callers),
            f"unexpected {symbol} caller roster or entry")
    require([pc - entry for pc in code if entry <= pc < end] == sites and
            b"".join(code[entry + i] for i in sites) == image[:size], f"wrong instructions for {symbol}")
    if window_hash:
        require([pc for _, pc, _ in calls] == reg[1], "wrong linked call coordinates")
        pcs = sorted(code)
        positions = {pc: i for i, pc in enumerate(pcs)}
        windows = []
        for caller, pc, raw in calls:
            i = positions[pc]
            head = [a for a in pcs[max(0, i-8):i] if labels[a] == caller]
            span = head + [pc, pc + len(raw)]
            require(head and all(a + len(code[a]) == b for a, b in zip(span, span[1:])),
                    "discontinuous caller setup")
            setups[pc] = b"".join(code[a] for a in head)
            windows.append([code[a].hex() for a in span])
        encoded = json.dumps(windows, separators=(",", ":")).encode()
        require(hashlib.sha256(encoded).hexdigest() == window_hash, "caller window differs")
    elif name in ("TlsHash", "MessageHash", "Reseed", "Random", "PeerIDOk", "HandshakeKeys", "OnFin", "FinMessage", "FinishedMac", "MaybeKeyUpdate", "KeyUpdate", "AppKeys", "NextRxKeys", "InstallKeys", "Unprotect", "HpCore", "InitialInstall", "InitialDerive", "DeriveKeys", "DeriveSecret", "ExpandLabel", "HkdfExtract", "SendVN", "FrameAck", "OnAck", "ConnTell", "StreamTell", "PacketBuild", "FramesOut", "AppFrames", "StreamOut", "StreamFrame", "OnClientHello", "OnEE", "TPRead", "TPWrite", "AckFrame", "OnLossTimer", "CryptoOut", "OnCR", "FrameNewCid", "FrameStream", "OnStreamFrame", "SegmentAdd", "CertExts", "DerTime"):
        # Bind the entire registered continuation of each incoming call.
        require([(entry, pc, list(raw)) for _, pc, raw in calls] ==
                [(base, pc, op) for base, pc, op, _ in reg], f"wrong {symbol} calls")
        continuations = {pc: bytes(span) for _, pc, _, span in reg}
    else:
        require([(entry, pc, list(raw), list(code[pc + len(raw)])) for _, pc, raw in calls] == reg,
                f"call site or continuation differs for {target} {symbol}")
    data, regions, relocs, fmt, page = ranges(objdump, path, target, image[:size], entry, symbol=symbol)
    protected, incoming = [(entry, image + fetch_tail), *children], []
    if pool:
        require(code.get(pool_start) == b"\xc3", "missing retry return before constants")
        protected.append((pool_start, pool))
    for caller, pc, raw in calls:
        resume = pc + len(raw)
        protected.extend([(pc, raw), (resume, code[resume])])
        incoming.append(dict(caller=caller, site=hex(pc), bytes=raw.hex(), continuation=hex(resume),
                             continuation_bytes=code[resume].hex()))
        if continuations is not None:
            following = continuations[pc]
            limit = resume + len(following)
            require(following and b"".join(code[p] for p in code if resume <= p < limit) == following,
                    f"wrong full continuation of {caller}")
            protected.append((resume, following))
            incoming[-1]["continuation_span"] = following.hex()
        if pc in setups:
            span = setups[pc]
            first = pc - len(span)
            require(first in code and span and b"".join(code[p] for p in code if first <= p < pc) == span,
                    f"incorrect caller setup for {symbol}")
            protected.append((first, span))
            incoming[-1].update(setup=hex(first), setup_bytes=span.hex())
    check_ranges(data, regions, relocs, protected, page)
    return dict(entry=hex(entry), format=fmt, calls=incoming, image_sha256=sha, retire_sites=sites,
                fetch_padding=(image[size:] + fetch_tail).hex())


def check(args, manifest, model, name, registrations):
    placements = {}
    for target, info in manifest["artifacts"].items():
        inputs = args.objdump, args.artifact_root / info["path"], target, model.read_bytes(), digest(model)
        # Lean prints a right-associated product as a flat tuple.
        if name in ("RangeInsert", "RangeRemove", "RangesRemove", "ConnHandle", "Handle"):
            sites, entry, details = registrations[target]
            reg = entry, details
        else:
            sites, reg = registrations[target]
        if name in ("RangeInsert", "RangeRemove"):
            checker = insert if name == "RangeInsert" else remove
            row = checker.check(*inputs)
            entry, expected = reg
            require(int(row["entry"], 16) == entry and row["retire_sites"] == sites, "wrong range image")
            edge, = row["calls"]
            if name == "RangeInsert":
                suffix = bytes.fromhex(edge["setup_bytes"] + edge["bytes"] + edge["continuation_bytes"])
                require(list(suffix) == expected, "wrong insertion caller suffix")
            else:
                require([(edge["displacement"], list(bytes.fromhex(edge["bytes"])),
                          list(bytes.fromhex(edge["continuation_bytes"])))] == expected, "wrong removal call")
        else:
            row = measure(*inputs, name, sites, reg)
        placements[target] = row
    return placements

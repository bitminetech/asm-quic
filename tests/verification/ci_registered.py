"""Model images and linked-site witnesses exported from reviewed Expected modules."""
import ast

import check_alpn_baseline as alpn
import check_cc_acked_baseline_linked as acked
import check_cc_lost_baseline as lost
import check_comparison_wrappers as wrappers
import check_connection_transitions as transitions
import check_recv_pn_calls as receiver
import check_copy_linked as copy
import check_equal_linked as equal
import check_mask_header_baseline as mask
import check_nonce_baseline as nonce
import check_pn_decode_baseline as pn
import check_pto_period_baseline as pto
import check_record_at_baseline as record
import check_registered_leaves as leaves
import check_packet_leaves as packets
import check_transport_leaves as transport
import check_buffer_leaves as buffers
import check_nested_calls as nested
import check_table_slots as slots
import check_certificate_leaves as certificates
import check_rtt_sample_baseline as rtt
import check_timer_calls as timers
import check_vget_baseline as vget
import check_vput_baseline as vput
import check_zero_linked as zero
import check_winsock as winsock
from ci_modules import digest, require

REGISTERED = {
    "ShellClose": (transport, "shell", False),
    "ShellFcntl": (transport, "shell", False),
    "ShellNow": (transport, "shell", False),
    "ShellClock": (transport, "shell", False),
    "ShellWait": (transport, "shell", False),
    "ShellNoConnreset": (transport, "shell", False),
    "ShellWsaStart": (transport, "shell", False),
    "ShellInit": (transport, "shell", False),
    "ShellAddress": (transport, "shell", False),
    "ShellSockaddr": (transport, "shell", False),
    "ShellSend": (transport, "shell", False),
    "ShellReceive": (transport, "shell", False),
    "ShellBind": (transport, "shell", False),
    "Action": (transport, "node", False),
    "PersistentCongestion": (transport, "recovery", False),
    "WakeAt": (transport, "node", False),
    "HeapRoom": (transport, "node", False),
    "Slot": (transport, "node", False),
    "Layout": (transport, "node", False),
    "Conn": (nested, "node", False),
    "Stream": (nested, "node", False),
    "ConnDeadline": (nested, "node", False),
    "OnClose": (nested, "node", False),
    "CheckEvent": (nested, "node", False),
    "OnStreamClose": (nested, "streams", False),
    "StreamLost": (nested, "streams", False),
    "HistoryReserve": (nested, "recovery", False),
    "DropSpaceRecords": (nested, "recovery", False),
    "V2": (nested, "packets", False),
    "V3": (packets, "packets", False),
    "TPInt": (nested, "tls", False),
    "TPWrite": (nested, "tls", False),
    "TPRead": (nested, "tls", False),
    "OnEE": (nested, "tls", False),
    "StreamFrame": (nested, "packets", False),
    "StreamOut": (nested, "packets", False),
    "AppFrames": (nested, "packets", False),
    "OnClientHello": (nested, "tls", False),
    "SetLossTimer": (nested, "recovery", False),
    "StateSize": (nested, "node", False),
    "RangesAdd": (transport, "streams", False),
    "RingTidy": (transport, "recovery", False),
    "StreamRead": (buffers, "packets", False),
    "CvPut": (buffers, "tls", False),
    "CertMessage": (buffers, "tls", False),
    "OnVN": (buffers, "packets", False),
    "CrxCompact": (buffers, "tls", False),
    "TlsAppend": (buffers, "tls", False),
    "AppendIn": (buffers, "tls", False),
    "ConnFindODCID": (transport, "connections", False),
    "ConnFind": (buffers, "connections", False),
    "HeapAlloc": (buffers, "node", False),
    "HeapFree": (buffers, "node", False),
    "CidPut": (transport, "packets", False),
    "CheckAddr": (transport, "node", True),
    "Room": (transport, "node", True),
    "RxLimits": (transport, "streams", False),
    "StreamFind": (transport, "streams", False),
    "StreamCredit": (transport, "streams", False),
    "AssignIDs": (transport, "streams", False),
    "CryptoUnacked": (transport, "recovery", False),
    "AddRef": (packets, "packets", False),
    "AppPending": (packets, "packets", False),
    "CrxTouches": (packets, "packets", False),
    "RefStream": (packets, "recovery", False),
    "StreamRef": (packets, "packets", False),
    "CertExts": (nested, "certificates", False),
    "DerTime": (nested, "certificates", False),
    "DerDigits": (certificates, "certificates", False),
    "ExtUnderstood": (certificates, "certificates", False),
    "CertSpki": (certificates, "certificates", True),
    "CertAlg": (certificates, "certificates", True),
    "LowS": (certificates, "certificates", True),
    "DerIntGet": (certificates, "certificates", False),
    "DerIntPut": (certificates, "certificates", False),
    "DerNext": (certificates, "certificates", False),
    "DerTake": (certificates, "certificates", False),
    "DerWrap": (certificates, "certificates", False),
    "PbKey": (certificates, "certificates", False),
    "Handle": (leaves, "node", False),
    # Replay nested calls after all of their callees have checked records.
    "StreamDropRx": (nested, "streams", False),
    "StreamNew": (nested, "streams", False),
    "OnOpenStream": (nested, "streams", False),
    "StreamFree": (nested, "streams", False),
    "StreamHandle": (nested, "node", False),
    "StreamTell": (nested, "streams", False),
    "ConnTell": (nested, "node", False),
    "ConnFree": (nested, "connections", False),
    "StreamDrop": (nested, "streams", False),
    "StreamResetLocal": (nested, "streams", False),
    "OnStreamWrite": (nested, "streams", False),
    "RecordSent": (nested, "recovery", False),
    "FrameClose": (nested, "packets", False),
    "PeerStream": (nested, "streams", False),
    "OnMaxStreamData": (nested, "streams", False),
    "OnStopSending": (nested, "streams", False),
    "CryptoOut": (nested, "tls", False),
    "SegmentAdd": (nested, "streams", False),
    "OnStreamFrame": (nested, "streams", False),
    "FrameStream": (nested, "packets", False),
    "OnResetStream": (nested, "streams", False),
    "OnStreamReset": (nested, "streams", False),
    "StreamAdvance": (nested, "streams", False),
    "StreamAcked": (nested, "streams", False),
    "RefLost": (nested, "recovery", False),
    "RefAcked": (nested, "recovery", False),
    "RecordGone": (nested, "recovery", False),
    "DerSigGet": (nested, "certificates", False),
    "DerSigPut": (nested, "certificates", False),
    "ConnHandle": (leaves, "node", False),
    "ConnAt": (slots, "node", False),
    "ConnIndex": (slots, "node", False),
    "StreamAt": (slots, "node", False),
    "StreamIndex": (slots, "node", False),
    "RangeRemove": (leaves, "recovery", False),
    "RangeInsert": (leaves, "recovery", False),
    "RecvPN": (receiver, "recovery", False),
    "RangesRemove": (leaves, "streams", False),
    "FrameNewCid": (leaves, "packets", False),
    "OnCR": (leaves, "tls", False),
    "SigalgsOk": (leaves, "tls", False),
    "AllocSlot": (leaves, "node", False),
    "AlpnLibp2p": (alpn, "tls", False),
    "RecordAt": (record, "recovery", False),
    "Nonce": (nonce, "packet-protection", False),
    "PNDecode": (pn, "packet-protection", False),
    "MaskHeader": (mask, "packet-protection", False),
    "Vget": (vget, "node", False),
    "Vput": (vput, "packets", False),
    "PTOPeriodUncapped": (pto, "connections", False),
    "CloseTimer": (timers, "connections", False),
    "IdleReset": (timers, "connections", False),
    "PhaseStart": (timers, "tls", False),
    "ConnClose": (transitions, "connections", False),
    "ConnDrain": (transitions, "connections", False),
    "CCLost": (lost, "recovery", False),
    "RTTSample": (rtt, "recovery", False),
    "Equal": (equal, "node", False),
    "CidIs": (wrappers, "tls", False),
    "BytesIs": (wrappers, "certificates", False),
    "Copy": (copy, "node", False),
    "DiscardSpace": (nested, "connections", False),
    "Confirm": (nested, "connections", False),
    "HandshakeComplete": (nested, "tls", False),
    "DetectLoss": (nested, "recovery", False),
    "AckFrame": (nested, "packets", False),
    "FramesOut": (nested, "packets", False),
    "PacketBuild": (nested, "packets", False),
    "OnLossTimer": (nested, "recovery", False),
    "Zero": (zero, "node", False),
    "CCAckedRFC": (acked, "recovery", False),
    "OnAck": (nested, "recovery", False),
    "TlsHash": (nested, "tls", False),
    "Reseed": (nested, "node", False),
    "Random": (nested, "node", False),
    "PeerIDOk": (nested, "tls", False),
    "HkdfExtract": (nested, "tls", False),
    "ExpandLabel": (nested, "packet-protection", False),
    "DeriveSecret": (nested, "tls", False),
    "DeriveKeys": (nested, "packet-protection", False),
    "InstallKeys": (nested, "tls", False),
    "NextRxKeys": (nested, "tls", False),
    "AppKeys": (nested, "tls", False),
    "HandshakeKeys": (nested, "tls", False),
    "KeyUpdate": (nested, "tls", False),
    "MaybeKeyUpdate": (nested, "tls", False),
    "FinishedMac": (nested, "tls", False),
    "FinMessage": (nested, "tls", False),
    "OnFin": (nested, "tls", False),
    "InitialDerive": (nested, "packet-protection", False),
    "InitialKeys": (nested, "packet-protection", False),
    "HpCore": (nested, "packet-protection", False),
    "Unprotect": (nested, "packet-protection", False),
    "InitialInstall": (nested, "packets", False),
    "SendVN": (nested, "packets", False),
    "MessageHash": (nested, "tls", False),
    "FrameAck": (nested, "packets", False),
}


def model_info(driver, isa):
    if driver in (copy, zero):
        return {"arm64": ("ARM64", "ARM64", "image"),
                "x86_64": ("X86", "X86_64", "image"),
                "riscv64": ("RISCV64", "RISCV64", "imageBytes")}[isa]
    if driver in (acked, equal, wrappers, timers, transitions, leaves, receiver, slots, certificates, packets, transport, buffers, nested):
        suffix = {"arm64": "ARM64", "x86_64": "X86_64", "riscv64": "RISCV64"}[isa]
        return suffix, suffix, "equalRequirements.image" if driver is acked else "registered"
    parts = driver.MODELS[isa]
    if driver in (lost, rtt):
        return parts[0], parts[0], "equalRequirements.image"
    if driver in (vget, vput, pto):
        return parts[0], parts[0], parts[1]
    return parts[:3]


def statements(name, prefix, system):
    if name == "ShellBind":
        root = "Quic.ShellUDP.Bind." + prefix.rsplit(".", 1)[1] + ".BindProof"
        return f"{root}.{system.capitalize()}Expected", f"{root}.bind_{system}_equal"
    if name == "ShellReceive":
        root = "Quic.ShellUDP.Receive." + prefix.rsplit(".", 1)[1] + ".ReceiveProof"
        return f"{root}.{system.capitalize()}Expected", f"{root}.receive_{system}_equal"
    if name == "ShellSend":
        root = "Quic.ShellUDP." + prefix.rsplit(".", 1)[1] + ".SendProof"
        return f"{root}.{system.capitalize()}Expected", f"{root}.send_{system}_equal"
    if name == "ShellWait":
        root = "Quic.ShellTime." + prefix.rsplit(".", 1)[1] + ".WaitProof"
        return f"{root}.{system.capitalize()}Expected", f"{root}.wait_{system}_equal"
    if name == "ShellClock":
        root = "Quic.ShellTime." + prefix.rsplit(".", 1)[1] + ".ClockProof"
        return f"{root}.{system.capitalize()}Expected", f"{root}.clock_{system}_equal"
    if name == "ShellFcntl":
        require(system == "macos", "unsupported descriptor target")
        return f"{prefix}.Expected", f"{prefix}.macos_equal"
    if name == "ShellNow":
        require(system == "windows", "unsupported clock target")
        return f"{prefix}.Expected", f"{prefix}.windows_equal"
    if name in winsock.SERVICES:
        require(system == "windows", "unsupported Winsock target")
        op = winsock.SERVICES[name][0]
        root = "Quic.Winsock." + prefix.rsplit(".", 1)[1]
        return f"{root}.{op.title()}Expected", f"{root}.{op}_equal"
    if name in ("Conn", "Stream"):
        arch = prefix.rsplit(".", 1)[1]
        root = "Quic.Lookup." + ("RVBody" if arch == "RISCV64" else arch)
        return f"{root}.{name}{system.capitalize()}Expected", f"{root}.{name.lower()}_{system}_equal"
    if name in ("Confirm", "HandshakeComplete", "DiscardSpace", "DetectLoss"):
        prefix = prefix.replace(f".{name}.", f".{name}.Machine.")
    if name == "OnStreamClose":
        prefix = prefix.replace(".OnStreamClose.", ".StreamClose.").replace(".RISCV64", ".RVBody")
    if name == "StreamLost":
        prefix = prefix.replace(".StreamLost.", ".StreamLoss.").replace(".RISCV64", ".RVBody")
    if name in ("HistoryReserve", "ConnDeadline", "OnClose", "OnStreamReset", "V3", "CheckEvent") and prefix.endswith(".RISCV64"):
        prefix = f"Quic.{name}.RVBody"
    if name == "TPInt":
        root = prefix + ".RegisteredTarget"
        return f"{root}.{system.capitalize()}Baseline", f"{root}.{system}_baseline_equal"
    if name == "SetLossTimer":
        root = "Quic.SetLossTimer.RFC9002." + prefix.rsplit(".", 1)[1]
        return f"{root}.{system.capitalize()}Baseline", f"{root}.{system}_baseline_equal"
    if name == "PersistentCongestion":
        arch = {"ARM64": "ARM", "X86_64": "X86", "RISCV64": "RV"}[prefix.rsplit(".", 1)[1]]
        root = "Quic.PersistentCongestion.Baseline"
        return f"{root}.{system.capitalize()}{arch}Expected", f"{root}.{system}_{arch.lower()}_equal"
    if name == "RingTidy":
        arch = {"ARM64": "Arm64", "X86_64": "X86", "RISCV64": "RV64"}[prefix.rsplit(".", 1)[1]]
        root = "Quic.RingTidy.Registered"
        return f"{root}.{system.capitalize()}{arch}Expected", f"{root}.{system}{arch}_equal"
    if name == "CrxCompact":
        return f"{prefix}.{system.capitalize()}Expected", f"{prefix}.{system}Equal"
    if name == "OnVN":
        return f"{prefix}.{system.capitalize()}AlignedEqual", f"{prefix}.{system}_aligned_equal"
    if name == "CidPut":
        arch = {"ARM64": "Arm", "X86_64": "X86", "RISCV64": "RV"}[prefix.rsplit(".", 1)[1]]
        root = "Quic.CidPut.Linked"
        return f"{root}.{system.capitalize()}{arch}Expected", f"{root}.{system}_{arch.lower()}_equal"
    if name == "AppPending":
        expected = prefix.replace("Quic.", "Quic.Expected.", 1)
        return f"{expected}.{system.capitalize()}Expected", f"{prefix}.{system}_equal"
    if name == "DerIntPut":
        arch = prefix.rsplit(".", 1)[1]
        return f"{prefix}.{system.capitalize()}Expected", f"{arch}.quic_der_int_put.{system}_equal"
    if name == "TlsAppend" or name in certificates.ALIGNED:
        return f"{prefix}.{system.capitalize()}AlignedExpected", f"{prefix}.{system}_aligned_equal"
    if name in ("CidIs", "BytesIs"):
        return f"{prefix}.{system.capitalize()}Equal", f"{prefix}.{system}_equal"
    if name in ("PTOPeriodUncapped", "CloseTimer", "IdleReset", "PhaseStart", "ConnClose", "ConnDrain"):
        return f"{prefix}.{system.capitalize()}Baseline", f"{prefix}.{system}_baseline_equal"
    return f"{prefix}.{system.capitalize()}Expected", f"{prefix}.{system}_equal"


def extract_ack(job, expected, prefix, isa):
    # Use both decoders. The legacy body begins immediately after the new gate.
    code = f"import {expected}\n"
    if isa == "x86_64":
        code += """
def starts (decode : List UInt8 → Option X86.Instr) : Nat → Nat → List UInt8 → List Nat
  | 0, _, _ => []
  | fuel + 1, off, bytes => match decode bytes with
    | none => []
    | some i => off :: starts decode fuel (off + i.len) (bytes.drop i.len)
"""
        sites = (f"(starts {prefix}.decodeGate {prefix}.gate.length 0 {prefix}.gate ++ "
                 f"starts Quic.CCAcked.X86_64.decode Quic.CCAcked.X86_64.bytes.length "
                 f"{prefix}.gate.length Quic.CCAcked.X86_64.bytes)")
    elif isa == "arm64":
        sites = f"((List.range {prefix}.words.length).map (· * 4))"
    else:
        sites = f"({prefix}.offsets ++ Quic.CCAcked.RISCV64.offsets.map (· + {prefix}.gate.length))"
    code += f'#eval IO.FS.writeBinFile "model.bin" ⟨{prefix}.equalRequirements.image.toArray⟩\n'
    code += '#eval IO.FS.writeBinFile "padding.bin" ⟨Quic.CCAckedRFC.Registered.terminalPadding.toArray⟩\n'
    targets = {k: v for k, v in lost.PROFILE.items() if k.endswith("-" + isa)}
    for target, profile in targets.items():
        code += (f'#eval IO.FS.writeFile "{target}.txt" (reprStr ('
                 f'(let s := Quic.CCAckedRFC.Registered.incoming .{profile}; '
                 f'(s.distance, s.call.map UInt8.toNat, s.continuation.map UInt8.toNat)), {sites}))\n')
    extract = job.out / "Ack.lean"
    extract.write_text(code)
    job.run("lean", extract)
    registrations = {k: ast.literal_eval((job.out / f"{k}.txt").read_text()) for k in targets}
    return job.out / "model.bin", (job.out / "padding.bin").read_bytes(), registrations


def extract_equal(job, expected, prefix, isa):
    code = (f"import {expected}\nopen Quic.Equal.Registered\n"
            "def caller : DirectCaller → String\n"
            '  | .onFin => "quic_on_fin"\n  | .onRetry => "quic_on_retry"\n  | .packetIn => "quic_packet_in"\n'
            'def tailCaller : TailCaller → String\n  | .cidIs => "quic_cid_is"\n  | .bytesIs => "quic_bytes_is"\n')
    targets = {k: v for k, v in record.PROFILE.items() if k.endswith("-" + isa)}
    for target, profile in targets.items():
        model = f"{prefix}.registered"
        if isa != "riscv64":
            model = f"({model} .{target.split('-')[0]})"
        code += (f'#eval IO.FS.writeBinFile "{target}.bin" ⟨{model}.image.toArray⟩\n'
                 f'#eval IO.FS.writeFile "{target}.txt" (reprStr (sites .{profile}, '
                 f'(incoming .{profile}).map (fun s => (caller s.caller, s.offset, s.call.map UInt8.toNat, '
                 's.first.map UInt8.toNat, s.second.map UInt8.toNat)), '
                 f'(tailIncoming .{profile}).map (fun s => (tailCaller s.caller, s.offset, s.jump.map UInt8.toNat))))\n')
    extract = job.out / "EqualSites.lean"
    extract.write_text(code)
    job.run("lean", extract)
    image = job.out / f"linux-{isa}.bin"
    for target in targets:
        require(image.read_bytes() == (job.out / f"{target}.bin").read_bytes(), "equality image differs by OS")
    return image, {k: ast.literal_eval((job.out / f"{k}.txt").read_text()) for k in targets}


def check_equal(args, manifest, image, registrations):
    placements = {}
    for target, info in manifest["artifacts"].items():
        row = equal.measure(args.artifact_root, target, info, args.objdump, expected=image.read_bytes())
        sites, direct, tails = registrations[target]
        require(row["sites"] == [list(site) for site in sites], f"instruction sites differ for {target}")
        require(direct == [(c["caller"], c["offset"], c["call"], c["first"], c["second"])
                           for c in row["calls"]], f"call or continuation differs for {target}")
        require(tails == [(c["caller"], c["offset"], c["call"]) for c in row["tails"]],
                f"tail transfer differs for {target}")
        system = target.split("-")[0]
        placements[target] = dict(row, entry=hex(row["entry"]), image_sha256=digest(image),
                                  format={"linux": "ELF", "windows": "PE", "macos": "Mach-O"}[system])
    return placements


def extract_memory(job, expected, prefix, isa):
    registered = prefix.rsplit(".", 1)[0] + ".Registered"
    code = f"import {expected}\n"
    targets = {k: v for k, v in record.PROFILE.items() if k.endswith("-" + isa)}
    for target, profile in targets.items():
        model = f"({prefix}.registered .{target.split('-')[0]})"
        image = f"{prefix}.image"
        padding = "([] : List Nat)"
        if isa == "riscv64":
            model = f"{prefix}.registered"
            image = f"(({prefix}.imageBytes.take {prefix}.bodyLength).map UInt8.ofBitVec)"
            padding = f"(({prefix}.imageBytes.drop {prefix}.bodyLength).map BitVec.toNat)"
        code += (f"example : {model}.image = {image} := rfl\n"
                 f'#eval IO.FS.writeFile "{target}.txt" (reprStr ('
                 f'{registered}.callCount .{profile}, ({prefix}.ordinary 0).map BitVec.toNat, {padding}))\n')
    code += f'#eval IO.FS.writeBinFile "model.bin" ⟨{image}.toArray⟩\n'
    extract = job.out / "Memory.lean"
    extract.write_text(code)
    job.run("lean", extract)
    return job.out / "model.bin", {k: ast.literal_eval((job.out / f"{k}.txt").read_text()) for k in targets}


def extract_sites(job, driver, expected, prefix, image_name, isa):
    if driver in (alpn, wrappers, timers, transitions, leaves, receiver, slots, certificates, packets, transport, buffers, nested):
        return driver.extract(job, expected, prefix, isa)
    if driver is equal:
        return extract_equal(job, expected, prefix, isa)
    if driver in (copy, zero):
        return extract_memory(job, expected, prefix, isa)
    args = job.bin / "lean", job.out, expected, prefix
    if driver is acked:
        return extract_ack(job, expected, prefix, isa)
    if driver in (lost, rtt):
        return driver.extract_registration(*args, isa, driver.MODELS[isa][-1])
    if driver in (vget, vput, pto):
        return driver.extract_registration(*args, image_name, isa, driver.MODELS[isa][-1])
    return driver.extract_registration(*args, image_name, isa)


def check_sites(args, manifest, driver, prefix, extracted):
    image, *data = extracted
    if driver in (alpn, wrappers, timers, transitions, leaves, receiver, slots, certificates, packets, transport, buffers, nested):
        return driver.check(args, manifest, image, *data)
    if driver is equal:
        return check_equal(args, manifest, image, data[0])
    if driver in (copy, zero):
        placements = {}
        for target, info in manifest["artifacts"].items():
            system, isa = target.split("-")
            path = args.artifact_root / info["path"]
            count, sites, padding = data[0][target]
            placement = driver.check(args.objdump, path, target, image.read_bytes())
            calls = placement["calls"]
            require(sites == driver.OFFSETS[isa] and bytes(padding).hex() == placement["fetch_padding"],
                    f"unexpected instruction addresses or fetch padding for {target}")
            require(len({c["offset"] for c in calls}) == len(calls) == count,
                    f"wrong incoming call count for {target}")
            require(all(len(bytes.fromhex(c["bytes"])) == (5 if isa == "x86_64" else 4)
                        and c["continuation_bytes"] for c in calls), f"invalid call or return site for {target}")
            placements[target] = dict(placement, image_sha256=digest(image), retire_sites=sites,
                                      format={"linux": "ELF", "windows": "PE", "macos": "Mach-O"}[system])
        return placements
    if driver is acked:
        padding, registrations = data
        placements = {}
        for target, info in manifest["artifacts"].items():
            path = args.artifact_root / info["path"]
            incoming, sites = registrations[target]
            placement = acked.check(args.objdump, path, target, image.read_bytes(), digest(image),
                                    padding, sizes=acked.RFC_SIZES)
            require(placement["retire_sites"] == sites, "different ACK instruction sites")
            entry = int(placement["entry"], 16)
            calls = [(entry - int(c["site"], 16), list(bytes.fromhex(c["bytes"])),
                      list(bytes.fromhex(c["continuation_bytes"]))) for c in placement["calls"]]
            require(calls == [incoming], "different ACK caller or continuation")
            placements[target] = placement
        return placements
    if driver is record:
        key = "verification/record-at-x86_64-llvm23.json"
        seal = {"checkers": {key: digest(record.HERE.parent / key)}}
        return driver.bind(args, seal, manifest, args.isa, prefix, image, *data)[0]
    if driver in (lost, rtt):
        return driver.bind(args, manifest, args.isa, prefix, image, *data)[0]
    # Drivers without an LLVM text map compare the instruction sites from
    # their Lean decoders with the full linked disassembly on each target.
    return driver.bind(args, {}, manifest, args.isa, prefix, image, *data)[0]

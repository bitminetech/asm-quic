"""Check the exact registered caller sites and all leaf instruction boundaries."""
import ast
from collections import Counter
import subprocess

import check_range_insert_linked as insert
import check_range_remove_linked as remove
from check_append_in_linked import instruction_bytes
from check_close_timer_baseline import PROFILES
from check_close_timer_baseline_linked import CALL, direct_target, ranges
from check_put16_linked import check_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS
from ci_modules import digest, require

NAMES = {
    "DerDigits": ("quic_der_digits", ["quic_der_time"] * 7),
    "CertAlg": ("quic_cert_alg", ["quic_cert_check"]),
    "ExtUnderstood": ("quic_ext_understood", ["quic_cert_exts"]),
    "LowS": ("quic_low_s", ["quic_host_verify"]),
    "Handle": ("quic_handle", ["quic_stream_handle"]),
    "ConnHandle": ("quic_conn_handle", ["quic_stream_tell", "quic_conn_tell", "quic_conn_tell"]),
    "RangeInsert": ("quic_range_insert", ["quic_recv_pn"]),
    "RangeRemove": ("quic_range_remove", ["quic_recv_pn"]),
    "RangesRemove": ("quic_ranges_remove", ["quic_stream_advance", "quic_stream_out"]),
    "SigalgsOk": ("quic_sigalgs_ok", ["quic_on_cr", "quic_on_client_hello"]),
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
    elif name == "AllocSlot":
        sites = f"{prefix}.sites" if isa != "arm64" else f"(List.range {prefix}.words.length).map (· * 4)"
        reg = (f"({root}.edges .{profile}).map fun e => (e.linkedEntry.toNat, e.linkedCall.toNat, "
               "e.bytes.map UInt8.toNat, e.continuation.map UInt8.toNat)")
    else:
        if isa == "riscv64":
            sites = f"{prefix}.sites"
        reg = (f"let p := Quic.Put24.Contract.Profile.{profile}; "
               "([Quic.SigalgsOk.Caller.certificateRequest, .clientHello].map fun c => "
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


def measure(objdump, path, target, image, sha, name, sites, reg, *, setups=None, fetch_tail=b''):
    isa = target.split("-")[1]
    symbol, callers = NAMES[name]
    setups = setups or {}
    if name in ("Handle", "ConnHandle"):
        entry, edges = reg
        setups = {entry + d: bytes(setup) for d, _, _, setup in edges}
        reg = [(entry, entry + d, op, resume) for d, op, resume, _ in edges]
    if name == "RangesRemove":
        entry, edges = reg
        reg = [(entry, entry - d, op, resume) for d, op, resume in edges]
    entry = reg[0][0]
    padding = 2 if isa == "riscv64" and name in ("SigalgsOk", "ExtUnderstood") else 0
    size = len(image) - padding
    end = entry + size
    entries, calls, code = [], [], {}
    label = ""
    for line in subprocess.check_output([objdump, "-d", path], text=True).splitlines():
        if m := LABEL.fullmatch(line):
            label = m[2]
            if label == symbol:
                entries.append(int(m[1], 16))
            continue
        if not (m := INSTRUCTION.fullmatch(line)):
            continue
        pc = int(m[1], 16)
        raw = code[pc] = instruction_bytes(m[2].strip(), isa)
        op, _, args = m[3].strip().partition("\t")
        if not BRANCHES[isa].fullmatch(op):
            continue
        match = TARGET_ADDRESS.search(args)
        dest = int(match[1], 16) if match else None
        if entry <= pc < end:
            require(op != CALL[isa] and dest is not None and dest - entry in sites,
                    f"unexpected branch at {pc:#x}")
        elif dest is not None and entry <= dest < end:
            require(op == CALL[isa] and direct_target(isa, pc, raw) == dest == entry,
                    f"unexpected incoming branch at {pc:#x}")
            calls.append((label, pc, raw))
    require(entries == [entry] and Counter(c for c, _, _ in calls) == Counter(callers),
            f"unexpected {symbol} caller roster or entry")
    require([pc - entry for pc in code if entry <= pc < end] == sites and
            b"".join(code[entry + i] for i in sites) == image[:size], f"wrong instructions for {symbol}")
    require([(entry, pc, list(raw), list(code[pc + len(raw)])) for _, pc, raw in calls] == reg,
            f"call site or continuation differs for {target} {symbol}")
    data, regions, relocs, fmt, page = ranges(objdump, path, target, image[:size], entry, symbol=symbol)
    protected, incoming = [(entry, image + fetch_tail)], []
    for caller, pc, raw in calls:
        resume = pc + len(raw)
        protected.extend([(pc, raw), (resume, code[resume])])
        incoming.append(dict(caller=caller, site=hex(pc), bytes=raw.hex(), continuation=hex(resume),
                             continuation_bytes=code[resume].hex()))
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

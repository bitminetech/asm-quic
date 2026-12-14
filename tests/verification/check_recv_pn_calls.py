"""Bind the receiver, its packet input call and both checked range edits."""
import ast
import hashlib
import subprocess

import check_range_insert_linked as insert
import check_range_remove_linked as remove
from check_append_in_linked import instruction_bytes
from check_close_timer_baseline import PROFILES
from check_close_timer_baseline_linked import CALL, direct_target, ranges
from check_put16_linked import check_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS
from ci_modules import digest, require

SYMBOL = "quic_recv_pn"
HELPERS = ("quic_range_insert", "quic_range_remove")


def extract(job, expected, prefix, isa):
    lines = [f"import {expected}", "open Quic.RecvPN.Linked Quic.Put24.Contract"]
    targets = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    for target, profile in targets.items():
        lines.append(f'#eval IO.FS.writeBinFile "{target}.recv" ⟨(recvCode .{profile}).bytes.toArray⟩')
        lines.append(f'#eval IO.FS.writeFile "{target}.sites" (reprStr '
                     f'(let p := Profile.{profile}; let b := binding p; '
                     '(b.entry.toNat, b.insertEntry.toNat, b.removeEntry.toNat, b.callerPrefix, '
                     'b.callerCall.toNat, b.insertCall.toNat, b.removeCall.toNat, '
                     '(callerCode p).map UInt8.toNat, (recvCode p).starts, '
                     '(insertCode p).bytes.map UInt8.toNat, (removeCode p).bytes.map UInt8.toNat)))')
    src = job.out / "ReceiverRegistration.lean"
    src.write_text("\n".join(lines) + "\n")
    job.run("lean", src)
    image = job.out / f"linux-{isa}.recv"
    for target in targets:
        require(digest(image) == digest(job.out / f"{target}.recv"), "receiver image differs")
    return image, {k: ast.literal_eval((job.out / f"{k}.sites").read_text()) for k in targets}


def measure(objdump, path, target, image, reg):
    isa = target.split("-")[1]
    start, add, drop, prefix, caller, ins, rem, window, offsets, add_image, drop_image = reg
    size = len(image) - (2 if isa == "riscv64" else 0)
    end = start + size
    label, code, symbols = "", {}, {}
    incoming, outgoing = [], []
    for line in subprocess.check_output([objdump, "-d", path], text=True).splitlines():
        if m := LABEL.fullmatch(line):
            label = m[2]
            symbols.setdefault(label, []).append(int(m[1], 16))
            continue
        if not (m := INSTRUCTION.fullmatch(line)):
            continue
        pc = int(m[1], 16)
        raw = code[pc] = instruction_bytes(m[2].strip(), isa)
        op, _, args = m[3].strip().partition("\t")
        if not BRANCHES[isa].fullmatch(op):
            continue
        dest = TARGET_ADDRESS.search(args)
        if not dest:
            require(not start <= pc < end, "unbound receiver branch")
            continue
        dest = int(dest[1], 16)
        if start <= pc < end:
            if start <= dest < end:
                require(dest - start in offsets and op != CALL[isa], "bad internal branch")
            else:
                require(op == CALL[isa] and direct_target(isa, pc, raw) == dest, "bad helper branch")
                outgoing.append((pc, dest))
        elif start <= dest < end:
            require(op == CALL[isa] and direct_target(isa, pc, raw) == dest == start, "bad receiver call")
            incoming.append((label, pc))
    require(symbols.get(SYMBOL) == [start] and incoming == [("quic_packet_in", caller)], "wrong receiver")
    require(sorted(outgoing) == sorted([(ins, add), (rem, drop)]), "wrong helpers")
    require([pc - start for pc in code if start <= pc < end] == offsets and
            b"".join(code[start + off] for off in offsets) == image[:size], "wrong receiver instructions")
    ret = caller + len(code[caller])
    setup = caller - prefix
    before = [pc for pc in code if setup <= pc < caller]
    require(len(before) == 10 and before[0] == setup and
            b"".join(code[pc] for pc in before + [caller, ret]) == bytes(window), "wrong packet input slice")
    data, regions, relocs, fmt, page = ranges(objdump, path, target, image[:size], start, symbol=SYMBOL)
    check_ranges(data, regions, relocs, [(start, image), (setup, bytes(window))], page)
    nested = {}
    for name, gate, pc, addr, model in zip(HELPERS, (insert, remove), (ins, rem), (add, drop),
                                           (bytes(add_image), bytes(drop_image))):
        # The RV64 receiver also binds the trailing halfword of each fetch window.
        size = gate.SIZES[isa]
        require(len(model) == size + (2 if isa == "riscv64" else 0), "wrong helper fetch span")
        check_ranges(data, regions, relocs, [(addr, model)], page)
        model = model[:size]
        leaf = gate.check(objdump, path, target, model, hashlib.sha256(model).hexdigest())
        edge, = leaf["calls"]
        require(leaf["entry"] == hex(addr) and edge["caller"] == SYMBOL and edge["site"] == hex(pc)
                and edge["bytes"] == code[pc].hex(), "wrong nested binding")
        nested[name] = leaf
    call = dict(caller="quic_packet_in", site=hex(caller), setup=hex(setup), setup_bytes=bytes(window[:prefix]).hex(),
                bytes=code[caller].hex(), continuation=hex(ret), continuation_bytes=code[ret].hex())
    return dict(entry=hex(start), format=fmt, calls=[call], nested=nested, retire_sites=offsets,
                image_sha256=hashlib.sha256(image).hexdigest(), fetch_padding=image[size:].hex())


def check(args, manifest, model, registrations):
    return {target: measure(args.objdump, args.artifact_root / info["path"], target,
                            model.read_bytes(), registrations[target])
            for target, info in manifest["artifacts"].items()}


def check_callees(entry, records):
    nested = entry["placement"]["nested"]
    require(set(nested) == set(HELPERS), "wrong receiver callee set")
    for name in HELPERS:
        matches = [r for r in records if r["function"] == name and r["os"] == entry["os"]]
        require(len(matches) == 1 and matches[0]["proof"] == "equal", "missing range callee")
        leaf = matches[0]
        for key in ("isa", "boundary", "source_commit", "artifact_sha256"):
            require(entry[key] == leaf[key], f"receiver callee differs at {key}")
        require(nested[name] == leaf["placement"] and nested[name]["entry"] == leaf["linked_entry"] and
                nested[name]["image_sha256"] == leaf["image_sha256"], "range placement mismatch")

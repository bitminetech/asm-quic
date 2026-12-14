"""Bind close and drain to the current callers, inherited return and timer."""
import ast
from collections import Counter
import subprocess

from check_append_in_linked import instruction_bytes
from check_close_timer_baseline import PROFILES
from check_close_timer_baseline_linked import CALL, direct_target, ranges, tail_target
from check_put16_linked import check_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS
from ci_modules import digest, require

TIMER = "quic_close_timer"
CALLERS = {
    "quic_conn_close": {"quic_packet_in": 2, "quic_on_dial": 1, "quic_on_close": 1},
    "quic_conn_drain": {"quic_packet_in": 1, "quic_frame_close": 1},
}


def extract(job, expected, prefix, isa):
    name = prefix.split(".")[1]
    close = name == "ConnClose"
    symbol = "quic_conn_close" if close else "quic_conn_drain"
    lines = [f"import {expected}"]
    if isa == "x86_64":
        lines.append(f"""
def starts : Nat → Nat → List UInt8 → List Nat
  | 0, _, _ => []
  | fuel + 1, off, bytes => match {prefix}.decode bytes with
    | none => []
    | some i => off :: starts fuel (off + i.len) (bytes.drop i.len)
""")
    targets = {k: v for k, v in PROFILES.items() if k.endswith("-" + isa)}
    for target, profile in targets.items():
        model = f"{prefix}.model" if isa == "riscv64" else f"({prefix}.model .{profile})"
        sites = f"Quic.{name}.Linked.sites " + (".combined " if close else "") + f".{profile}"
        starts = {"x86_64": "starts image.length 0 image", "arm64": "(List.range (image.length / 4)).map (· * 4)",
                  "riscv64": f"{prefix}.offsets"}[isa]
        lines.append(f'#eval IO.FS.writeBinFile "{target}.conn" ⟨{model}.image.toArray⟩')
        lines.append(f'#eval IO.FS.writeFile "{target}.sites" (reprStr '
                     f'(let s := {sites}; let image := {model}.image; '
                     f'(s.{"close" if close else "drain"}.toNat, s.timer.toNat, s.timerCall.toNat, s.pto.toNat, '
                     f's.callers.map (fun c => (c.callPC.toNat, c.call.map UInt8.toNat, '
                     f'c.continuation.map UInt8.toNat)), {starts})))')
    source = job.out / "ConnectionRegistration.lean"
    source.write_text("\n".join(lines) + "\n")
    job.run("lean", source)
    return (job.out / f"linux-{isa}.conn", symbol,
            {k: ast.literal_eval((job.out / f"{k}.sites").read_text()) for k in targets})


def measure(objdump, path, target, symbol, image, registration):
    isa = target.split("-")[1]
    start, timer, nested, pto, sites, offsets = registration
    end = start + len(image)
    label, code, symbols = "", {}, {}
    calls, tails, protected = [], [], [(start, image)]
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
            require(not start <= pc < end, "unbound connection branch")
            continue
        dest = int(dest[1], 16)
        if start <= pc < end:
            if start <= dest < end:
                require(dest - start in offsets and op != CALL[isa], "invalid internal connection branch")
            else:
                require(tail_target(isa, pc, raw) == dest == timer, "unexpected timer transfer")
                tails.append(dict(caller=symbol, site=hex(pc), bytes=raw.hex(), target=hex(dest), **{"return": "inherited"}))
        elif start <= dest < end:
            require(op == CALL[isa] and direct_target(isa, pc, raw) == dest == start, "bad connection entry")
            calls.append((label, pc, raw))
    require(symbols.get(symbol) == [start] and symbols.get(TIMER) == [timer] and
            symbols.get("quic_pto_period") == [pto], "wrong connection or callee address")
    require([pc - start for pc in code if start <= pc < end] == offsets and
            b"".join(code[start + off] for off in offsets) == image, "wrong connection instructions")
    require(len(tails) == 1 and Counter(c for c, _, _ in calls) == CALLERS[symbol], "wrong caller or tail count")
    require([(pc, list(raw), list(code[pc + len(raw)])) for _, pc, raw in calls] == sites,
            "connection incoming branch or continuation differs")
    incoming = []
    for caller, pc, raw in calls:
        ret = pc + len(raw)
        protected.extend([(pc, raw), (ret, code[ret])])
        incoming.append(dict(caller=caller, site=hex(pc), bytes=raw.hex(), continuation=hex(ret),
                             continuation_bytes=code[ret].hex()))
    data, regions, relocations, fmt, page = ranges(objdump, path, target, image, start, symbol=symbol)
    check_ranges(data, regions, relocations, protected, page)
    return dict(entry=hex(start), format=fmt, calls=incoming, tail=tails[0], retire_sites=offsets,
                timer_call=hex(nested), pto_entry=hex(pto))


def check(args, manifest, image, symbol, registrations):
    placements = {}
    for target, info in manifest["artifacts"].items():
        model = image.parent / f"{target}.conn"
        row = measure(args.objdump, args.artifact_root / info["path"], target, symbol,
                      model.read_bytes(), registrations[target])
        placements[target] = dict(row, image_sha256=digest(model))
    return placements


def check_callee(entry, callee):
    require(callee["function"] == TIMER and callee["proof"] == "equal", "wrong connection callee")
    for key in ("os", "isa", "boundary", "source_commit", "artifact_sha256"):
        require(entry[key] == callee[key], f"timer differs at {key}")
    edge, timer = entry["placement"], callee["placement"]
    matches = [c for c in timer["calls"] if c["caller"] == entry["function"]]
    require(matches == [edge["tail"]] and edge["tail"]["target"] == callee["linked_entry"] and
            edge["timer_call"] == timer["nested"]["site"] and edge["pto_entry"] == timer["pto_entry"],
            "wrong connection tail transfer or nested PTO binding")

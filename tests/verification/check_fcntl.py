"""Bind the descriptor adapter and both callers to the macOS libSystem import."""
import ast
import re
import subprocess

import check_registered_leaves as leaves
from check_put16_linked import macho_ranges
from ci_modules import digest, require


def check_import(objdump, path, thunk, slot, symbol="_fcntl"):
    sections = subprocess.check_output(
        [objdump, "--macho", "--indirect-symbols", path], text=True)
    segment = None
    hits = {}
    for line in sections.splitlines():
        header = re.fullmatch(r"Indirect symbols for \(([^)]+)\) \d+ entries", line)
        if header:
            segment = header[1]
        entry = re.fullmatch(r"0x([0-9a-fA-F]+)\s+(\d+)\s+(\S+)", line)
        if entry and int(entry[1], 16) in (thunk, slot):
            addr = int(entry[1], 16)
            require(addr not in hits and entry[3] == symbol, "wrong indirect symbol")
            hits[addr] = (segment, int(entry[2]))
    require(thunk in hits and slot in hits and hits[thunk][0] == "__TEXT,__stubs"
            and hits[slot] == ("__DATA,__la_symbol_ptr", hits[thunk][1]), "wrong libSystem stub or slot")
    bindings = subprocess.check_output(
        [objdump, "--macho", "--bind", "--lazy-bind", "--weak-bind", path], text=True)
    matches = [line.split() for line in bindings.splitlines()
               if len(line.split()) >= 3 and line.split()[2].startswith("0x")
               and int(line.split()[2], 16) == slot]
    require(len(matches) == 1 and matches[0][:2] == ["__DATA", "__la_symbol_ptr"]
            and matches[0][3:] == ["libSystem", symbol], "wrong libSystem binding")
    regions, _ = macho_ranges(path.read_bytes(), objdump, path)
    modes = [mode for addr, extent, _, mode, _ in regions if addr <= slot and slot + 8 <= addr + extent]
    require(slot % 8 == 0 and modes == ["rw"], "invalid libSystem slot mapping")


def extract_check(job, args, manifest, expected, name):
    target = "macos-" + args.isa
    require(set(manifest["artifacts"]) == {target}, "unsupported descriptor profile")
    arch = {"arm64": "arm", "x86_64": "x86"}[args.isa]
    model, coords = job.out / f"{name}.bin", job.out / f"{name}.txt"
    source = job.out / f"Extract{name}.lean"
    source.write_text(f"""import {expected}
open Quic.ShellFcntl
def wrapper := image .{arch}
def incoming (c : Caller) :=
  let s := wrapper.site c
  (s.caller.toNat, s.setup.map UInt8.toNat, s.callBytes.map UInt8.toNat, s.continuation.map UInt8.toNat)
#eval IO.FS.writeBinFile "{model.name}" ⟨wrapper.code.toArray⟩
#eval IO.FS.writeFile "{coords.name}" (reprStr (let m := wrapper
  (m.entry.toNat, m.offsets, [incoming .nonblock, incoming .cloexec], m.nativeCall, m.resume,
   m.thunk.toNat, m.stub.map UInt8.toNat, m.iat.toNat)))
""")
    job.run("lean", source)
    entry, sites, callers, outgoing, resume, thunk, stub, slot = ast.literal_eval(coords.read_text())
    path = args.artifact_root / manifest["artifacts"][target]["path"]
    require(resume == outgoing + (4 if arch == "arm" else 5) and resume in sites, "wrong fcntl return")
    binding = leaves.measure(
        args.objdump, path, target, model.read_bytes(), digest(model), name, sites,
        [(entry, pc, call, cont) for pc, _, call, cont in callers],
        setups={pc: bytes(setup) for pc, setup, _, _ in callers},
        nested={entry + outgoing: thunk}, children=[(thunk, bytes(stub))])
    check_import(args.objdump, path, thunk, slot)
    binding.update(native_call=hex(entry + outgoing), resume=hex(entry + resume), thunk=hex(thunk),
                   thunk_bytes=bytes(stub).hex(), import_slot=hex(slot), api="libSystem!_fcntl")
    return model, {target: binding}

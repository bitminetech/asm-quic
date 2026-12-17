"""Bind Windows helpers, their callers, native calls, PE thunks and named imports."""
import ast
from struct import unpack_from

import check_registered_leaves as leaves
from check_put16_linked import pe_ranges
from ci_modules import digest, require

SERVICES = {
    "ShellWsaStart": ("startup", "WSAStartup"),
    "ShellNoConnreset": ("reset", "WSAIoctl"),
}
WINDOWS_ONLY = frozenset(SERVICES) | {"ShellNow"}
CLOCK_APIS = ("QueryPerformanceCounter", "QueryPerformanceFrequency")


def check_import(data, slot, api, library_name="ws2_32.dll"):
    """The loader resolves exactly this name at the modeled IAT slot."""
    regions, relocations = pe_ranges(data)
    pe, = unpack_from("<I", data, 0x3c)
    opt = pe + 24
    base, = unpack_from("<Q", data, opt + 24)
    imports, size = unpack_from("<II", data, opt + 112 + 8)
    iat, length = unpack_from("<II", data, opt + 112 + 12 * 8)
    require(base + iat <= slot and slot + 8 <= base + iat + length and slot % 8 == 0,
            "slot outside PE IAT")
    require(relocations[-1] == (base + iat, length), "unrecognized IAT mapping")

    def read(rva, width):
        address = base + rva
        candidates = [(off + address - start, mode) for start, extent, off, mode, _ in regions
                      if start <= address and address + width <= start + extent]
        require(len(candidates) == 1, "ambiguous PE import mapping")
        pos, mode = candidates[0]
        require("r" in mode and "x" not in mode and pos + width <= len(data), "invalid PE import section")
        require(all(address + width <= loc or loc + n <= address for loc, n in relocations[:-1]),
                "relocation overlaps import")
        return data[pos:pos + width]

    def name(rva):
        raw = bytearray()
        for i in range(512):
            byte = read(rva + i, 1)
            if byte == b"\0":
                return raw.decode("ascii")
            raw.extend(byte)
        raise ValueError("unterminated PE import name")

    matches = []
    for off in range(0, size - 19, 20):
        desc = unpack_from("<IIIII", read(imports + off, 20))
        if not any(desc):
            break
        lookup, stamp, _, library, dest = desc
        require(lookup and dest and not stamp, "missing lookup table or pre-bound PE image")
        dll = name(library).lower()
        for i in range(0, length, 8):
            word, = unpack_from("<Q", read(lookup + i, 8))
            here = base + dest + i
            require(here % 8 == 0 and base + iat <= here and here + 8 <= base + iat + length,
                    "invalid import destination")
            require(unpack_from("<Q", read(dest + i, 8))[0] == word, "inconsistent PE import tables")
            if not word:
                break
            if here == slot:
                require(word < 2**32, "expected a named import")
                matches.append((dll, name(word + 2)))
        else:
            raise ValueError("unterminated PE lookup table")
    else:
        raise ValueError("unterminated PE import directory")
    require(matches == [(library_name, api)], "unexpected Windows import")


def extract_check(job, args, manifest, expected, name):
    if name == "ShellNow":
        return extract_clock(job, args, manifest, expected, name)
    operation, api = SERVICES[name]
    target = "windows-" + args.isa
    require(set(manifest["artifacts"]) == {target}, "unsupported Winsock profile")
    arch = {"arm64": "arm", "x86_64": "x86"}[args.isa]
    model, coords = job.out / f"{name}.bin", job.out / f"{name}.txt"
    source = job.out / f"Extract{name}.lean"
    source.write_text(f"""import {expected}
open Quic.Winsock
def programImage := image .{arch} .{operation}
#eval IO.FS.writeBinFile "{model.name}" ⟨programImage.code.toArray⟩
#eval IO.FS.writeFile "{coords.name}" (reprStr (let m := programImage
  (m.entry.toNat, m.setup.map UInt8.toNat, m.caller.toNat, m.callBytes.map UInt8.toNat,
   m.continuation.map UInt8.toNat, m.offsets, m.nativeCall, m.resume,
   m.thunk.toNat, m.stub.map UInt8.toNat, m.iat.toNat)))
""")
    job.run("lean", source)
    entry, setup, pc, call, continuation, sites, outgoing, resume, thunk, stub, slot = ast.literal_eval(
        coords.read_text())
    path = args.artifact_root / manifest["artifacts"][target]["path"]
    require(resume == outgoing + (4 if arch == "arm" else 5) and resume in sites, "wrong native return")
    binding = leaves.measure(
        args.objdump, path, target, model.read_bytes(), digest(model), name, sites,
        [(entry, pc, call, continuation)], setups={pc: bytes(setup)},
        nested={entry + outgoing: thunk}, children=[(thunk, bytes(stub))])
    check_import(path.read_bytes(), slot, api)
    binding.update(native_call=hex(entry + outgoing), resume=hex(entry + resume), thunk=hex(thunk),
                   thunk_bytes=bytes(stub).hex(), import_slot=hex(slot), api="WS2_32.dll!" + api)
    return model, {target: binding}


def extract_clock(job, args, manifest, expected, name):
    target = "windows-" + args.isa
    require(set(manifest["artifacts"]) == {target}, "unsupported performance counter profile")
    arch = {"arm64": "arm", "x86_64": "x86"}[args.isa]
    model, coords = job.out / f"{name}.bin", job.out / f"{name}.txt"
    source = job.out / f"Extract{name}.lean"
    source.write_text(f"""import {expected}
open Quic.ShellNow
def clock := image .{arch}
def incoming (c : Caller) :=
  let s := clock.site c
  (s.caller.toNat, s.setup.map UInt8.toNat, s.callBytes.map UInt8.toNat, s.continuation.map UInt8.toNat)
def nativeSite (q : Query) :=
  let s := clock.native q
  (s.nativeCall, s.resume, s.thunk.toNat, s.stub.map UInt8.toNat, s.iat.toNat)
#eval IO.FS.writeBinFile "{model.name}" ⟨clock.code.toArray⟩
#eval IO.FS.writeFile "{coords.name}" (reprStr
  (clock.entry.toNat, clock.offsets, [incoming .wait, incoming .clock],
   [nativeSite .counter, nativeSite .frequency]))
""")
    job.run("lean", source)
    entry, sites, callers, imports = ast.literal_eval(coords.read_text())
    path = args.artifact_root / manifest["artifacts"][target]["path"]
    data = path.read_bytes()
    require(len(callers) == len(imports) == 2 and imports[0][0] < imports[1][0],
            "incomplete clock calls or wrong call order")
    natives = []
    for api, (outgoing, resume, thunk, stub, slot) in zip(CLOCK_APIS, imports):
        require(resume == outgoing + (4 if arch == "arm" else 5) and resume in sites,
                "wrong native clock return")
        check_import(data, slot, api, "kernel32.dll")
        natives.append(dict(native_call=hex(entry + outgoing), resume=hex(entry + resume),
                            thunk=hex(thunk), thunk_bytes=bytes(stub).hex(),
                            import_slot=hex(slot), api="KERNEL32.dll!" + api))
    binding = leaves.measure(
        args.objdump, path, target, model.read_bytes(), digest(model), name, sites,
        [(entry, pc, call, cont) for pc, _, call, cont in callers],
        setups={pc: bytes(setup) for pc, setup, _, _ in callers},
        nested={entry + pc: thunk for pc, _, thunk, _, _ in imports},
        children=[(thunk, bytes(stub)) for _, _, thunk, stub, _ in imports])
    binding.update(natives=natives)
    return model, {target: binding}

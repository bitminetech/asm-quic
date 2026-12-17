"""Bind shell shutdown to free_node, complete code, native transfers and imports."""
import ast

import check_fcntl
import check_registered_leaves as leaves
import check_winsock
from ci_modules import digest, require


def services(system, isa):
    if system == "linux":
        return [("linux!close", {"arm64": 52, "x86_64": 36, "riscv64": 50}[isa],
                 2 if isa == "x86_64" else 4)]
    calls = [("libSystem!_close", 48 if isa == "arm64" else 31, 4 if isa == "arm64" else 5)]
    if system == "windows":
        calls = [("WS2_32.dll!" + api, off, 4 if isa == "arm64" else 5)
                 for api, off in zip(("closesocket", "WSACleanup"),
                                     (48, 56) if isa == "arm64" else (31, 39))]
    return calls


def check_placement(system, isa, placement):
    calls = placement["calls"]
    require(len(calls) == 1 and calls[0]["caller"] == ("_free_node" if system == "macos" else "free_node")
            and calls[0]["setup_bytes"] and calls[0]["continuation_bytes"], "wrong shutdown caller")
    entry = int(placement["entry"], 16)
    native = placement.get("natives", [])
    expected = services(system, isa)
    require(len(native) == len(expected), "incomplete shutdown services")
    for row, (api, offset, size) in zip(native, expected):
        require(row["api"] == api and row["native_call"] == hex(entry + offset)
                and row["resume"] == hex(entry + offset + size)
                and {offset, offset + size} <= set(placement["retire_sites"]), "wrong shutdown call")
    if system != "linux":
        for key in ("thunk", "thunk_bytes", "import_slot"):
            require(all(r[key] for r in native) and len({r[key] for r in native}) == len(native),
                    "incomplete or aliased shutdown imports")


def extract_check(job, args, manifest, expected, name):
    isa = args.isa
    arch = {"arm64": "Arm", "x86_64": "X86", "riscv64": "RV"}[isa]
    source = job.out / f"Extract{name}.lean"
    text = f"""import {expected}
open Quic.ShellClose
def emit (label : String) (m : Image) : IO Unit := do
  IO.FS.writeBinFile (label ++ ".bin") ⟨m.code.toArray⟩
  let native := m.imports.map fun b => (b.thunk.toNat, b.code.map UInt8.toNat, b.slot.toNat)
  IO.FS.writeFile (label ++ ".txt") (reprStr
    (m.entry.toNat, m.offsets, m.caller.toNat, m.setup.map UInt8.toNat,
     m.callBytes.map UInt8.toNat, m.continuation.map UInt8.toNat, native))
"""
    for target in manifest["artifacts"]:
        system = target.split("-")[0]
        text += f'#eval emit "{name}-{target}" (image .{system}{arch})\n'
    source.write_text(text)
    job.run("lean", source)
    placements = {}
    for target, artifact in manifest["artifacts"].items():
        system = target.split("-")[0]
        path = args.artifact_root / artifact["path"]
        model = job.out / f"{name}-{target}.bin"
        coords = job.out / f"{name}-{target}.txt"
        entry, sites, caller, setup, call, cont, stubs = ast.literal_eval(coords.read_text())
        apis = services(system, isa)
        require(len(stubs) == (0 if system == "linux" else len(apis)), "wrong shutdown stub count")
        native, outgoing, children = [], {}, []
        for index, (api, off, width) in enumerate(apis):
            row = dict(api=api, native_call=hex(entry + off), resume=hex(entry + off + width))
            native.append(row)
            if system == "linux":
                trap = {"arm64": "010000d4", "x86_64": "0f05", "riscv64": "73000000"}[isa]
                require(model.read_bytes()[off:off + width].hex() == trap, "wrong Linux close trap")
                continue
            thunk, code, slot = stubs[index]
            outgoing[entry + off] = thunk
            children.append((thunk, bytes(code)))
            if system == "windows":
                check_winsock.check_import(path.read_bytes(), slot, api.split("!")[1])
            else:
                check_fcntl.check_import(args.objdump, path, thunk, slot, "_close")
            row.update(thunk=hex(thunk), thunk_bytes=bytes(code).hex(), import_slot=hex(slot))
        binding = leaves.measure(args.objdump, path, target, model.read_bytes(), digest(model), name,
                                 sites, [(entry, caller, call, cont)], setups={caller: bytes(setup)},
                                 nested=outgoing, children=children)
        binding["natives"] = native
        check_placement(system, isa, binding)
        placements[target] = binding
    return job.out / f"{name}-linux-{isa}.bin", placements

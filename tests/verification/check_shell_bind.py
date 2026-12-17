"""Check bind's caller, helper calls, system calls and resolved native imports."""
import ast

import check_fcntl
import check_registered_leaves as leaves
import check_winsock
from ci_modules import digest, require

HELPERS = ("quic_shell_sockaddr", "quic_shell_address", "quic_shell_fcntl",
           "quic_shell_wsa_start", "quic_shell_no_connreset")
API = {
    "linux": ("socket", "setsockopt", "bind", "getsockname", "close"),
    "macos": ("socket", "setsockopt", "bind", "getsockname", "close"),
    "windows": ("socket", "setsockopt", "bind", "getsockname", "closesocket", "WSACleanup", "ioctlsocket"),
}


def services(system):
    native = [dict(linux="linux!", macos="libSystem!_", windows="ws2_32.dll!")[system] + s
              for s in API[system]]
    encode, decode, flags, startup, reset = HELPERS
    setup = {"linux": [native[0]], "macos": [native[0], flags, flags],
             "windows": [startup, native[0], native[-1], reset]}[system]
    return (setup + [native[1]] * 3 + [encode, native[2], native[3], decode, decode, native[4]]
            + ([native[5]] if system == "windows" else []))


def extract_check(job, args, manifest, expected):
    arch = {"arm64": "Arm", "x86_64": "X86", "riscv64": "RV"}[args.isa]
    source = job.out / "ExtractShellBind.lean"
    text = f"""import {expected}
open Quic.ShellUDP.Bind
def index : Child → Nat
  | .encode => 0 | .decode => 1 | .fcntl => 2 | .startup => 3 | .reset => 4
def emit (label : String) (m : Image) : IO Unit := do
  IO.FS.writeBinFile (label ++ ".bin") ⟨m.code.toArray⟩
  let native := m.imports.map fun b => (b.thunk.toNat, b.code.map UInt8.toNat, b.slot.toNat)
  let sites := m.sites.map fun c => (c.caller.toNat, c.setup.map UInt8.toNat,
    c.callBytes.map UInt8.toNat, c.continuation.map UInt8.toNat)
  let children := m.children.map fun c => (index c.1, c.2.toNat)
  let edges := m.transfers.map fun t => (t.off, t.resume, (match t.dest with
    | .kernel => 0 | .child f => 1 + index f | .api i => 6 + i : Nat))
  IO.FS.writeFile (label ++ ".txt") (reprStr
    (m.entry.toNat, m.offsets, sites, native, children, edges))
"""
    for target in manifest["artifacts"]:
        system = target.split("-")[0]
        text += f'#eval emit "ShellBind-{target}" (image .bind .{system}{arch})\n'
    source.write_text(text)
    job.run("lean", source)
    bindings = {}
    for target, artifact in manifest["artifacts"].items():
        system = target.split("-")[0]
        path = args.artifact_root / artifact["path"]
        model = job.out / f"ShellBind-{target}.bin"
        coords = job.out / f"ShellBind-{target}.txt"
        entry, sites, calls, stubs, children, edges = ast.literal_eval(coords.read_text())
        apis = () if system == "linux" else API[system]
        require(len(stubs) == len(apis), "incorrect bind imports")
        for (thunk, _, slot), api in zip(stubs, apis):
            if system == "macos":
                check_fcntl.check_import(args.objdump, path, thunk, slot, "_" + api)
            else:
                check_winsock.check_import(path.read_bytes(), slot, api)
        expected_services = services(system)
        require(len(edges) == len(expected_services) and
                [i for i, _ in children] == [i for i, h in enumerate(HELPERS) if h in expected_services],
                "incorrect bind call roster")
        rows, outgoing = [], {}
        for (pc, after, dest), service in zip(edges, expected_services):
            width = (2 if dest == 0 else 5) if args.isa == "x86_64" else 4
            require(after == pc + width and pc in sites and after in sites, "wrong bind resume")
            row = dict(site=hex(entry + pc), resume=hex(entry + after), service=service)
            if service in HELPERS:
                index = HELPERS.index(service)
                require(dest == 1 + index, "wrong bind helper")
                outgoing[entry + pc] = dict(children)[index]
                row.update(target=hex(outgoing[entry + pc]))
            elif system == "linux":
                op = {"arm64": "010000d4", "x86_64": "0f05", "riscv64": "73000000"}[args.isa]
                require(dest == 0 and model.read_bytes()[pc:after].hex() == op, "wrong bind syscall")
            else:
                index = apis.index(service.split("!")[1].removeprefix("_"))
                require(dest == 6 + index, "wrong bind import")
                thunk, stub, slot = stubs[index]
                outgoing[entry + pc] = thunk
                row.update(target=hex(thunk), thunk_bytes=bytes(stub).hex(), import_slot=hex(slot))
            rows.append(row)
        binding = leaves.measure(
            args.objdump, path, target, model.read_bytes(), digest(model), "ShellBind", sites,
            [(entry, pc, call, cont) for pc, _, call, cont in calls],
            setups={pc: bytes(setup) for pc, setup, _, _ in calls}, nested=outgoing,
            children=[(thunk, bytes(stub)) for thunk, stub, _ in stubs])
        binding.update(services=rows)
        bindings[target] = binding
    return job.out / f"ShellBind-linux-{args.isa}.bin", bindings


def check_placement(record, records):
    system, isa = record["os"], record["isa"]
    placement = record["placement"]
    prefix = "_" if system == "macos" else ""
    calls = placement["calls"]
    require(len(calls) == 1 and calls[0]["caller"] == prefix + "make_node"
            and calls[0]["setup_bytes"] and calls[0]["continuation_bytes"], "incomplete bind caller")
    rows = placement["services"]
    require([r["service"] for r in rows] == services(system), "wrong bind service sequence")
    base = int(record["linked_entry"], 16)
    prev = base
    for row in rows:
        service = row["service"]
        site, resume = int(row["site"], 16), int(row["resume"], 16)
        width = (2 if service.startswith("linux!") else 5) if isa == "x86_64" else 4
        require(prev <= site and resume == site + width and
                all(x - base in placement["retire_sites"] for x in (site, resume)), "wrong bind continuation")
        prev = resume
        if service in HELPERS:
            matches = [r for r in records if r["function"] == service and r["os"] == system and r["isa"] == isa]
            require(len(matches) == 1, "missing or duplicate bind helper")
            child = matches[0]
            require(child["artifact_sha256"] == record["artifact_sha256"] and
                    child["linked_entry"] == row["target"], "wrong bind helper target")
            require(sum(c["caller"] == prefix + "quic_shell_bind" and c["site"] == row["site"]
                        and c["continuation"] == row["resume"] and bool(c["setup_bytes"])
                        and bool(c["continuation_bytes"]) for c in child["placement"]["calls"]) == 1,
                    "unmatched bind helper call")
        elif system != "linux":
            require(all(row[k] for k in ("target", "thunk_bytes", "import_slot")), "missing bind import")

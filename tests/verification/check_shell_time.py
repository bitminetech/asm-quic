"""Compare linked time and UDP code with the seven reviewed loader profiles."""
import ast

import check_fcntl
import check_registered_leaves as leaves
import check_winsock
from ci_modules import digest, require

UDP = {"ShellSend": ("quic_shell_sockaddr", "sendto"),
       "ShellReceive": ("quic_shell_address", "recvfrom")}
IMPORTS = {
    ("macos", "ShellSend"): (("libSystem", "_sendto"),),
    ("macos", "ShellReceive"): (("libSystem", "_recvfrom"),),
    ("windows", "ShellSend"): (("ws2_32.dll", "sendto"),),
    ("windows", "ShellReceive"): (("ws2_32.dll", "recvfrom"),),
    ("macos", "ShellWait"): (("libSystem", "_clock_gettime_nsec_np"), ("libSystem", "_poll")),
    ("macos", "ShellClock"): (("libSystem", "_clock_gettime_nsec_np"), ("libSystem", "_getentropy")),
    ("windows", "ShellWait"): (("ws2_32.dll", "WSAPoll"), ("kernel32.dll", "Sleep")),
    ("windows", "ShellClock"): (("kernel32.dll", "GetSystemTimeAsFileTime"), ("bcrypt.dll", "BCryptGenRandom")),
}


def extract_check(job, args, manifest, expected, name):
    isa = args.isa
    arch = {"arm64": "Arm", "x86_64": "X86", "riscv64": "RV"}[isa]
    routine = name.removeprefix("Shell").lower()
    group, child_field = ("UDP", "adapter") if name in UDP else ("Time", "counter")
    source = job.out / f"Extract{name}.lean"
    text = f"""import {expected}
open Quic.Shell{group}
def emit (label : String) (m : Image) : IO Unit := do
  IO.FS.writeBinFile (label ++ ".bin") ⟨m.code.toArray⟩
  let native := m.imports.map fun b => (b.thunk.toNat, b.code.map UInt8.toNat, b.slot.toNat)
  let sites := m.sites.map fun c => (c.caller.toNat, c.setup.map UInt8.toNat,
    c.callBytes.map UInt8.toNat, c.continuation.map UInt8.toNat)
  let edges := m.transfers.map fun t => (t.off, t.resume, (match t.dest with
    | .{child_field} => 1 | .syscall => 0 | .stub i => i+2 : Nat))
  IO.FS.writeFile (label ++ ".txt") (reprStr
    (m.entry.toNat, m.offsets, sites, native, m.{child_field}.toNat, edges))
"""
    for target in manifest["artifacts"]:
        system = target.split("-")[0]
        text += f'#eval emit "{name}-{target}" (image .{routine} .{system}{arch})\n'
    source.write_text(text)
    job.run("lean", source)
    bindings = {}
    for target, artifact in manifest["artifacts"].items():
        system = target.split("-")[0]
        path = args.artifact_root / artifact["path"]
        model = job.out / f"{name}-{target}.bin"
        coords = job.out / f"{name}-{target}.txt"
        entry, sites, callers, stubs, child, edges = ast.literal_eval(coords.read_text())
        apis = IMPORTS.get((system, name), ())
        require(len(stubs) == len(apis), "wrong shell stub count")
        for (thunk, _, slot), (library, api) in zip(stubs, apis):
            if system == "macos":
                check_fcntl.check_import(args.objdump, path, thunk, slot, api)
            else:
                check_winsock.check_import(path.read_bytes(), slot, api, library)
        rows, outgoing = [], {}
        services = ["clock_gettime", "clock_gettime", "getrandom"] if routine == "clock" else ["clock_gettime", "ppoll"]
        if name in UDP:
            service = 0 if system == "linux" else 2
            expected_order = [1, service] if name == "ShellSend" else [service, 1]
            services = [UDP[name][1]] * 2
        elif system == "linux":
            expected_order = [0] * len(services)
        elif system == "windows":
            expected_order = [1, 2, 3]
        else:
            expected_order = [2, 2, 3] if routine == "clock" else [2, 3]
        require([edge[2] for edge in edges] == expected_order, "wrong service sequence")
        for index, (pc, after, dest) in enumerate(edges):
            width = (2 if dest == 0 else 5) if isa == "x86_64" else 4
            require(after == pc + width and pc in sites and after in sites, "wrong shell resume")
            row = dict(site=hex(entry + pc), resume=hex(entry + after))
            if dest == 0:
                op = {"arm64": "010000d4", "x86_64": "0f05", "riscv64": "73000000"}[isa]
                require(model.read_bytes()[pc:after].hex() == op, "wrong shell syscall instruction")
                row.update(service="linux!" + services[index])
            elif dest == 1:
                outgoing[entry + pc] = child
                row.update(service=UDP[name][0] if name in UDP else "quic_shell_now", target=hex(child))
            else:
                thunk, stub, slot = stubs[dest - 2]
                outgoing[entry + pc] = thunk
                row.update(service="!".join(apis[dest - 2]), target=hex(thunk),
                           thunk_bytes=bytes(stub).hex(), import_slot=hex(slot))
            rows.append(row)
        binding = leaves.measure(
            args.objdump, path, target, model.read_bytes(), digest(model), name, sites,
            [(entry, pc, call, cont) for pc, _, call, cont in callers],
            setups={pc: bytes(setup) for pc, setup, _, _ in callers}, nested=outgoing,
            children=[(thunk, bytes(stub)) for thunk, stub, _ in stubs])
        binding.update(services=rows)
        bindings[target] = binding
    return job.out / f"{name}-linux-{isa}.bin", bindings


def check_address(name, record, callee):
    edge = record["placement"]["services"][0 if name == "ShellSend" else 1]
    require(edge["service"] == callee["function"] == UDP[name][0]
            and record["os"] == callee["os"] and record["isa"] == callee["isa"]
            and record["artifact_sha256"] == callee["artifact_sha256"]
            and edge["target"] == callee["linked_entry"], "wrong UDP adapter")
    caller = ("_" if record["os"] == "macos" else "") + record["function"]
    require(sum(c["caller"] == caller and c["site"] == edge["site"]
                and c["continuation"] == edge["resume"] and c["setup_bytes"] != ""
                and c["continuation_bytes"] != ""
                for c in callee["placement"]["calls"]) == 1, "unmatched UDP call")


def check_counter(record, counter):
    edge = record["placement"]["services"][0]
    require(edge["service"] == counter["function"] == "quic_shell_now"
            and counter["os"] == record["os"] == "windows" and record["isa"] == counter["isa"]
            and record["artifact_sha256"] == counter["artifact_sha256"]
            and edge["target"] == counter["linked_entry"], "wrong time adapter")
    require(sum(call["caller"] == record["function"] and call["site"] == edge["site"]
                and call["continuation"] == edge["resume"]
                for call in counter["placement"]["calls"]) == 1, "unmatched time call")


def check_placement(name, record):
    system, isa = record["os"], record["isa"]
    placement = record["placement"]
    calls = placement["calls"]
    require(len(calls) == {"ShellSend": 1, "ShellReceive": 2, "ShellWait": 2, "ShellClock": 7}[name]
            and all(c["setup_bytes"] and c["continuation_bytes"] for c in calls),
            "incomplete shell caller binding")
    rows = placement.get("services", [])
    if name in UDP:
        adapter, service = UDP[name]
        native = "linux!" + service if system == "linux" else "!".join(IMPORTS[system, name][0])
        expected = [adapter, native] if name == "ShellSend" else [native, adapter]
    elif system == "linux":
        expected = (["linux!clock_gettime", "linux!clock_gettime", "linux!getrandom"]
                    if name == "ShellClock" else ["linux!clock_gettime", "linux!ppoll"])
    else:
        expected = ["!".join(api) for api in IMPORTS[system, name]]
        if system == "windows":
            expected.insert(0, "quic_shell_now")
        elif name == "ShellClock":
            expected.insert(0, expected[0])
    require([row["service"] for row in rows] == expected, "wrong shell services")
    prev = int(placement["entry"], 16)
    for row in rows:
        width = (2 if row["service"].startswith("linux!") else 5) if isa == "x86_64" else 4
        site = int(row["site"], 16)
        require(prev <= site and int(row["resume"], 16) == site + width, "wrong shell continuation")
        prev = site + width
        if system != "linux" and not row["service"].startswith("quic_shell_"):
            require(all(row[k] for k in ("target", "thunk_bytes", "import_slot")), "missing shell import")

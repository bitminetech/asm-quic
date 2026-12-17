"""Consume only the proof job's per-run evidence in the results job."""
from pathlib import Path
import json
import re

from check_comparison_wrappers import CALLERS as WRAPPERS, check_callee
from ci_modules import BINARIES, MODELS, digest, require
from ci_registered import buffers, model_info, nested, statements
from ci_replay import bind_check, close_check, time_check, artifact_name, boundary, systems_for, winsock
from ci_replay import IMAGES, LEAVES, admission, expected_module, image_digest, module_name, symbol, timers, transitions, receiver

PROFILES = {
    "arm64": ("linux", "windows", "macos"),
    "x86_64": ("linux", "windows", "macos"),
    "riscv64": ("linux",),
}
BOUNDARIES = {"linux": "ELF", "windows": "PE", "macos": "Mach-O"}


def checked(directory, build, source, review, run, attempt):
    """Only called for successful verification jobs downloaded from this run."""
    require(re.fullmatch("[0-9a-f]{40}", source) and re.fullmatch("[0-9a-f]{40}", review),
            "invalid build or review identity")
    verified = set()
    for isa, systems in PROFILES.items():
        path = Path(directory) / f"equal-{isa}.json"
        require(path.is_file() and not path.is_symlink(), f"missing {isa} proof evidence")
        report = json.loads(path.read_text())
        for key, value in dict(source=source, review=review, run=run, attempt=attempt,
                               isa=isa, tools=BINARIES, models=json.loads(json.dumps(MODELS))).items():
            require(report[key] == value, f"wrong {key} in {path}")
        entries = {(r["function"], r["os"]): r for r in report["records"]}
        require(len(entries) == len(report["records"]) == sum(
            len(systems_for(name, isa)) for name in IMAGES),
                f"incomplete or duplicate proof records in {path}")
        for name in IMAGES:
            required_systems = systems_for(name, isa)
            if not required_systems:
                continue
            function = symbol(name)
            suffix, namespace, _ = model_info(LEAVES[name][0], isa)
            prefix = f"Quic.{name}.{namespace}"
            for proof_module in (expected_module(name, suffix), "Proofs." + module_name(name, suffix)):
                require(proof_module in report["modules"], f"missing {proof_module}")
            if isa == "riscv64":
                require("Models.RISCV64Platform" in report["modules"], "missing RV64 platform")
                if name in ("CCAckedRFC", "AllocSlot"):
                    require("Models.RISCV64Dispatch" in report["modules"], "missing RV64 dispatcher check")
            for system in required_systems:
                key = (function, system)
                require(key in entries, f"missing {isa} record for {key}")
                r = entries[key]
                runner = Path(build) / f"{system}-{isa}" / artifact_name(name, system)
                require(runner.is_file() and not runner.is_symlink(), f"missing {runner}")
                expected, theorem = statements(name, prefix, system)
                required = dict(proof="equal", isa=isa, source_commit=source,
                                boundary=BOUNDARIES[system] + "/" + boundary(name), theorem=theorem,
                                expected=expected,
                                image_sha256=image_digest(name, isa, system), artifact_sha256=digest(runner))
                for field, value in required.items():
                    require(r[field] == value, f"invalid {field} for {key} on {isa}")
                if function in WRAPPERS:
                    require(("quic_equal", system) in entries, "missing comparison callee")
                    check_callee(r, entries["quic_equal", system])
                elif function in nested.CALLEES:
                    nested.check_callee(r, entries.values())
                elif function == buffers.WRAPPER:
                    require((buffers.LEAF, system) in entries, "missing transcript callee")
                    buffers.check_callee(r, entries[buffers.LEAF, system])
                elif function == receiver.SYMBOL:
                    receiver.check_callees(r, entries.values())
                elif function in transitions.CALLERS:
                    require((transitions.TIMER, system) in entries, "missing close timer")
                    transitions.check_callee(r, entries[transitions.TIMER, system])
                elif function in timers.SYMBOLS:
                    require((timers.PTO, system) in entries, "missing timer callee")
                    timers.check_callee(r, entries[timers.PTO, system])
                elif function == admission.GATE:
                    require((admission.RING, system) in entries, "missing admission callee")
                    admission.check_callee(r, entries[admission.RING, system])
                placement = r["placement"]
                if name == "ShellBind":
                    bind_check.check_placement(r, entries.values())
                elif name in time_check.UDP:
                    time_check.check_placement(name, r)
                    child = time_check.UDP[name][0]
                    require((child, system) in entries, "missing UDP adapter")
                    time_check.check_address(name, r, entries[child, system])
                elif name in ("ShellClock", "ShellWait"):
                    time_check.check_placement(name, r)
                    if system == "windows":
                        require(("quic_shell_now", system) in entries, "missing time adapter")
                        time_check.check_counter(r, entries["quic_shell_now", system])
                elif name == "ShellClose":
                    close_check.check_placement(system, isa, placement)
                elif name == "ShellFcntl":
                    require(placement["api"] == "libSystem!_fcntl"
                            and len(placement["calls"]) == 2
                            and all(placement[k] for k in ("native_call", "resume", "thunk",
                                                          "thunk_bytes", "import_slot")),
                            f"missing fcntl import binding for {key}")
                elif name == "ShellNow":
                    natives = placement.get("natives", [])
                    require([n["api"] for n in natives] ==
                            ["KERNEL32.dll!" + api for api in winsock.CLOCK_APIS]
                            and len(placement["calls"]) == 2
                            and all(all(n[k] for n in natives) and natives[0][k] != natives[1][k]
                                    for k in ("native_call", "resume", "thunk", "thunk_bytes", "import_slot")),
                            f"missing or inconsistent clock imports for {key}")
                elif name in winsock.SERVICES:
                    require(placement["api"] == "WS2_32.dll!" + winsock.SERVICES[name][1]
                            and all(placement[k] for k in ("native_call", "resume", "thunk",
                                                          "thunk_bytes", "import_slot")),
                            f"missing import binding for {key}")
                require(placement["entry"] == r["linked_entry"] and
                        placement["image_sha256"] == r["image_sha256"] and
                        len(placement["calls"]) == r["call_count"] > 0, f"bad binding for {key}")
            verified.add((function, isa))
    return verified

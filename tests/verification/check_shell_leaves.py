"""Bind native shell helpers to the linked loop on each supported OS."""
import ast

import check_registered_leaves as leaves
from ci_modules import digest, require


# Direct call, first continuation instruction, and the four instructions
# immediately preceding the call, in the registered call-site order.
INIT = {
    "linux-arm64": [
        ("424c0094", "c00700b5", "888e02f808008092e00314aa89a210a9"),
    ],
    "linux-riscv64": [
        ("ef002136", "65e1", "1305000b9304840208f42685"),
    ],
    "linux-x86_64": [
        ("e8f7340100", "4885c0", "48c78338010000ffffffff4c8d732848c74328b00000004c89f7"),
    ],
    "macos-arm64": [
        ("514c0094", "600700b5", "898e02f80900809288a610a9e00314aa"),
    ],
    "macos-x86_64": [
        ("e83d350100", "4885c0", "49c78738010000ffffffff498d5f2849c74728b00000004889df"),
    ],
    "windows-arm64": [
        ("2e6c0094", "e00700b5", "888e02f808008092e00314aa89a210a9"),
    ],
    "windows-x86_64": [
        ("e8e1d70100", "4885c0", "48c78338010000ffffffff4c8d732848c74328b00000004c89f7"),
    ],
}

ADDRESS = {
    "linux-arm64": [
        ("7bffff97", "690640f9", "f7420091f60200f9e1220091e0830191"),
        ("74ffff97", "000080d2", "29050091690600f9a1220091e0830191"),
        ("03ffff97", "deffff17", "4a01098b8a0a00f9e1620091e0830191"),
    ],
    "linux-riscv64": [
        ("eff0ffe4", "83b28400", "c10a23b04a0193858a008818"),
        ("eff07fe3", "0145", "850223b45400938589008818"),
        ("eff09fc9", "71b7", "16932338690093858a018818"),
    ],
    "linux-x86_64": [
        ("e830feffff", "488b4308", "4e8d7433104d892e498d7608488d3c24"),
        ("e813feffff", "b800000000", "48ffc048894308498d742408488d3c24"),
        ("e8acfcffff", "eb84", "4d89661048014510498d7618488d3c24"),
    ],
    "macos-arm64": [
        ("6fffff97", "690640f9", "f7420091f60200f9e1220091e0830191"),
        ("68ffff97", "000080d2", "29050091690600f9a1220091e0830191"),
        ("f9feff97", "e0ffff17", "4a01098b8a0a00f9e1620091e0830191"),
    ],
    "macos-x86_64": [
        ("e8dbfdffff", "488b4308", "4e8d7433104d892e498d7608488d3c24"),
        ("e8befdffff", "b800000000", "48ffc048894308498d742408488d3c24"),
        ("e862fcffff", "eb8a", "4d89661048014510498d7618488d3c24"),
    ],
    "windows-arm64": [
        ("58ffff97", "690640f9", "f7420091f60200f9e1220091e0830191"),
        ("51ffff97", "000080d2", "29050091690600f9a1220091e0830191"),
        ("dffeff97", "deffff17", "4a01098b8a0a00f9e1620091e0830191"),
    ],
    "windows-x86_64": [
        ("e896fdffff", "488b4308", "4e8d7433104d892e498d7608488d7c2430"),
        ("e878fdffff", "b800000000", "48ffc048894308498d742408488d7c2430"),
        ("e805fcffff", "e97affffff", "4d89661048014510498d7618488d7c2430"),
    ],
}

SOCKADDR = {
    "linux-arm64": [
        ("77ffff97", "e24340f9", "010000d4e00314aae1830191e2030291"),
        ("2affff97", "e54340f9", "f80a40f9c0620091e1830191e2030291"),
    ],
    "linux-riscv64": [
        ("eff0ffe3", "4a66", "730000004a858c181009"),
        ("eff0bfd2", "ca67", "03bb0a0113058a018c181009"),
    ],
    "linux-x86_64": [
        ("e82bfeffff", "488b542420", "0f054889ef488d3424488d542420"),
        ("e829fdffff", "4c8b4c2420", "4c8b740310498d7d18488d3424488d542420"),
    ],
    "macos-arm64": [
        ("63ffff97", "e24340f9", "ec200094e00314aae1830191e2030291"),
        ("1affff97", "e54340f9", "f80a40f9c0620091e1830191e2030291"),
    ],
    "macos-x86_64": [
        ("e8c9fdffff", "8b542420", "e844a400004889ef488d3424488d542420"),
        ("e8d9fcffff", "448b4c2420", "4c8b740310498d7d18488d3424488d542420"),
    ],
    "windows-arm64": [
        ("50ffff97", "e24340f9", "7e030094e00314aae1830191e2030291"),
        ("06ffff97", "e54340f9", "f80a40f9c0620091e1830191e2030291"),
    ],
    "windows-x86_64": [
        ("e888fdffff", "4c89e9", "e84a0e00004889ef488d742430488d542450"),
        ("e888fcffff", "488d442430", "4c8b740310498d7d18488d742430488d542428"),
    ],
}


def extract_check(job, args, manifest, expected, prefix, name):
    windows = {"ShellSockaddr": SOCKADDR, "ShellAddress": ADDRESS, "ShellInit": INIT}[name]
    cases = ("true", "false") if name == "ShellInit" else (".ipv4", ".ipv6")
    source = job.out / f"Extract{name}.lean"
    code = [f"import {expected}", f"open Quic.{name}.Registered",
            "set_option maxRecDepth 9000"]
    for target in manifest["artifacts"]:
        system, isa = target.split("-")
        profile = system + {"x86_64": "X86", "arm64": "Arm", "riscv64": "RV"}[isa]
        reg = prefix + ".registered" + ("" if isa == "riscv64" else f" .{system}")
        code.extend([
            f'#eval IO.FS.writeBinFile "{target}.bin" ⟨({reg}).image.toArray⟩',
            f'#eval IO.FS.writeFile "{target}.txt" (reprStr ((linkedEntry .{profile}).toNat, '
            f'(linkedCalls .{profile}).map BitVec.toNat, '
            f'(({reg}).plan {cases[0]} ++ ({reg}).plan {cases[1]}).map Site.offset))',
        ])
    source.write_text("\n".join(code) + "\n")
    job.run("lean", source)
    placements = {}
    for target, artifact in manifest["artifacts"].items():
        model = job.out / f"{target}.bin"
        entry, calls, offsets = ast.literal_eval((job.out / f"{target}.txt").read_text())
        reg, setups = [], {}
        for pc, (op, ret, setup) in zip(calls, windows[target], strict=True):
            reg.append((entry, pc, list(bytes.fromhex(op)), list(bytes.fromhex(ret))))
            setups[pc] = bytes.fromhex(setup)
        require(len(setups) == len(calls), f"duplicate shell caller on {target}")
        placements[target] = leaves.measure(
            args.objdump, args.artifact_root / artifact["path"], target, model.read_bytes(),
            digest(model), name, sorted(set(offsets)), reg, setups=setups)
    return job.out / f"linux-{args.isa}.bin", placements

"""Bind native shell helpers to the linked loop on each supported OS."""
import ast

import check_registered_leaves as leaves
from ci_modules import digest, require


# Direct call, first continuation instruction, and the four instructions
# immediately preceding the call, in the registered call-site order.
SOCKADDR = {
    "linux-arm64": [
        ("7effff97", "e24340f9", "010000d4e00314aae1830191e2030291"),
        ("32ffff97", "e54340f9", "f80a40f9c0620091e1830191e2030291"),
    ],
    "linux-riscv64": [
        ("eff07fe5", "4a66", "730000004a858c181009"),
        ("eff0bfd4", "ca67", "03bb0a0113058a018c181009"),
    ],
    "linux-x86_64": [
        ("e855feffff", "488b542420", "0f054889ef488d3424488d542420"),
        ("e859fdffff", "4c8b4c2420", "4c8b740310498d7d18488d3424488d542420"),
    ],
    "macos-arm64": [
        ("75ffff97", "e24340f9", "c8210094e00314aae1830191e2030291"),
        ("2effff97", "e54340f9", "f80a40f9c0620091e1830191e2030291"),
    ],
    "macos-x86_64": [
        ("e82dfeffff", "8b542420", "e8ddac00004889ef488d3424488d542420"),
        ("e839fdffff", "448b4c2420", "4c8b740310498d7d18488d3424488d542420"),
    ],
    "windows-arm64": [
        ("5bffff97", "e24340f9", "7d030094e00314aae1830191e2030291"),
        ("12ffff97", "e54340f9", "f80a40f9c0620091e1830191e2030291"),
    ],
    "windows-x86_64": [
        ("e8c7fdffff", "4c89e9", "e8490e00004889ef488d742430488d542450"),
        ("e8c8fcffff", "488d442430", "4c8b740310498d7d18488d742430488d542428"),
    ],
}


def extract_check(job, args, manifest, expected, prefix):
    source = job.out / "ExtractSockaddr.lean"
    code = [f"import {expected}", "open Quic.ShellSockaddr.Registered",
            "set_option maxRecDepth 9000"]
    for target in manifest["artifacts"]:
        system, isa = target.split("-")
        profile = system + {"x86_64": "X86", "arm64": "Arm", "riscv64": "RV"}[isa]
        reg = prefix + ".registered" + ("" if isa == "riscv64" else f" .{system}")
        code.extend([
            f'#eval IO.FS.writeBinFile "{target}.bin" ⟨({reg}).image.toArray⟩',
            f'#eval IO.FS.writeFile "{target}.txt" (reprStr ((linkedEntry .{profile}).toNat, '
            f'(linkedCalls .{profile}).map BitVec.toNat, '
            f'(({reg}).plan .ipv4 ++ ({reg}).plan .ipv6).map Site.offset))',
        ])
    source.write_text("\n".join(code) + "\n")
    job.run("lean", source)
    placements = {}
    for target, artifact in manifest["artifacts"].items():
        model = job.out / f"{target}.bin"
        entry, calls, offsets = ast.literal_eval((job.out / f"{target}.txt").read_text())
        reg, setups = [], {}
        for pc, (op, ret, setup) in zip(calls, SOCKADDR[target], strict=True):
            reg.append((entry, pc, list(bytes.fromhex(op)), list(bytes.fromhex(ret))))
            setups[pc] = bytes.fromhex(setup)
        require(len(setups) == len(calls), f"duplicate shell caller on {target}")
        placements[target] = leaves.measure(
            args.objdump, args.artifact_root / artifact["path"], target, model.read_bytes(),
            digest(model), "ShellSockaddr", sorted(set(offsets)), reg, setups=setups)
    return job.out / f"linux-{args.isa}.bin", placements

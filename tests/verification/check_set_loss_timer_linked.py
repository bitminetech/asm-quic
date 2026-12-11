"""Bind the loss timer, its callers, and its nested executions in a sealed runner."""

from collections import Counter
import hashlib

from pathlib import Path
import subprocess
import sys
import tempfile

from check_space_linked import lean_bytes

from check_linked_leaf import macho, module, require
from check_pto_period_baseline_linked import check as check_pto
from check_space_linked import PROFILE, check as check_space
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS

RUNNER = Path(__file__).resolve().parents[1] / "runner"
sys.path.insert(0, str(RUNNER))
from check_rd24_linked import direct_target, encoded_bytes  # noqa: E402

SYMBOL = "quic_set_loss_timer"
CALLERS = {"quic_discard_space": 1, "quic_on_retry": 1, "quic_record_sent": 1,
           "quic_on_ack": 1, "quic_on_loss_timer": 2}
NESTED = {"quic_space": 2, "quic_pto_period": 2}
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}
# The early loss path joins the same epilogue as the final loss path.
TAIL_BRANCH = {"x86_64": bytes.fromhex("e944010000"),
               "arm64": bytes.fromhex("52000014"),
               "riscv64": bytes.fromhex("f5a0")}
TAIL_DISPLACEMENT = {"x86_64": 329, "arm64": 328, "riscv64": 236}
X86_RESTORES = tuple(bytes.fromhex(x) for x in ("415f", "415e", "415d", "415c", "5d", "5b", "c3"))
ARM_RESTORES = tuple(bytes.fromhex(x) for x in ("fb7345a9", "f96b44a9", "f76343a9", "f55b42a9", "f35341a9"))
RV_RESTORES = tuple(bytes.fromhex(x) for x in ("8260", "2264", "c264", "6269", "8279", "227a",
                                               "c27a", "627b", "866b", "266c", "c66c", "666d", "867d"))

# Each caller passes its connection and the address of the node's ST_NOW word.
ARGUMENT_SETUP = {
    "x86_64": (bytes.fromhex("4889df"), bytes.fromhex("498db7d0000000")),
    "arm64": (bytes.fromhex("e00313aa"), bytes.fromhex("61430391")),
    "riscv64": (bytes.fromhex("2685"), bytes.fromhex("93850c0d")),
}


def disassemble(objdump, artifact, isa, image, entry, callees):
    lines = subprocess.check_output([objdump, "-d", artifact], text=True).splitlines()
    entries = [int(m[1], 16) for line in lines if (m := LABEL.fullmatch(line)) and m[2] == SYMBOL]
    require(entries == [entry], "timer symbol differs from registered entry")
    caller = ""
    instructions, edges, nested, offsets = {}, [], [], []
    reached = bytearray()
    for line in lines:
        if label := LABEL.fullmatch(line):
            caller = label[2]
            continue
        if not (decoded := INSTRUCTION.fullmatch(line)):
            continue
        site, raw, asm = int(decoded[1], 16), decoded[2].strip(), decoded[3].strip()
        raw = bytes.fromhex(raw) if " " in raw else encoded_bytes(raw, isa)
        instructions[site] = raw
        mnemonic, _, operands = asm.partition("\t")
        target = TARGET_ADDRESS.search(operands) if BRANCHES[isa].fullmatch(mnemonic) else None
        target = int(target[1], 16) if target else None
        inside = entry <= site < entry + len(image)
        if target is not None and not inside and entry <= target < entry + len(image):
            require(mnemonic == CALL[isa] and target == direct_target(isa, site, raw) == entry,
                    f"unexpected incoming edge at {site:#x}")
            edges.append((caller, site, raw))
        if inside:
            require(site == entry + len(reached), "gap in decoded timer image")
            offsets.append(site - entry)
            reached.extend(raw)
            if mnemonic == CALL[isa]:
                require(target in callees and target == direct_target(isa, site, raw),
                        f"unexpected nested call at {site:#x}")
                nested.append((callees[target], site, raw))
            elif mnemonic in {"ret", "retq"}:
                require(site + len(raw) == entry + len(image), "early return in timer image")
            elif BRANCHES[isa].fullmatch(mnemonic):
                require(target is not None and entry <= target < entry + len(image),
                        f"timer branch leaves the registered image at {site:#x}")
    require(reached == image, "linked timer bytes differ from the Lean image")
    require(Counter(caller for caller, _, _ in edges) == CALLERS, "unexpected loss timer caller roster")
    require(Counter(callee for callee, _, _ in nested) == NESTED, "unexpected nested call roster")
    return instructions, sorted(edges, key=lambda edge: edge[1]), nested, offsets


def ranges(objdump, artifact, target, image, entry):
    os_name, isa = target.split("-")
    data = artifact.read_bytes()
    if os_name == "macos":
        info = macho(artifact, image, SYMBOL, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "Mach-O entry differs from disassembler")
        regions, relocations = macho_ranges(data, objdump, artifact)
        return data, regions, relocations, "Mach-O", 16384 if isa == "arm64" else 4096
    with tempfile.TemporaryDirectory(prefix="set-loss-timer-symbol-") as scratch:
        symbol = Path(scratch) / "timer.bin"
        symbol.write_bytes(image)
        digest = hashlib.sha256(image).hexdigest()
        if os_name == "linux":
            elf = module(RUNNER / "check_put16_arm64_image.py", "timer_elf")
            elf.check(artifact, symbol, digest, SYMBOL, len(image), 0, len(image),
                      {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa])
            regions, relocations = elf_ranges(data, isa)
            return data, regions, relocations, "ELF", 4096
        pe = module(RUNNER / "check_put16_arm64_pe.py", "timer_pe")
        pe.check_image(artifact, symbol, digest, SYMBOL, {"x86_64": 0x8664, "arm64": 0xaa64}[isa])
        regions, relocations = pe_ranges(data)
        return data, regions, relocations, "PE", 4096


def return_tail(isa, start, shared, instructions):
    """Follow the registered forward join and exact stack-only epilogue."""
    pc = start
    path = []

    def take():
        nonlocal pc
        code = instructions[pc]
        path.append((pc, code))
        pc += len(code)
        return code

    def exact(insns):
        for code in insns:
            require(take() == code, f"unexpected restore at {path[-1][0]:#x}")

    if instructions[pc] == TAIL_BRANCH[isa]:
        require(start + TAIL_DISPLACEMENT[isa] == shared,
                f"early timer continuation at {start:#x} misses the shared epilogue")
        take()
        pc = shared
    if isa == "x86_64":
        adjust = take()
        require(adjust[:3] in (bytes.fromhex("4883c4"), bytes.fromhex("4881c4"))
                and len(adjust) == (4 if adjust[1] == 0x83 else 7)
                and int.from_bytes(adjust[3:], "little", signed=True) > 0,
                "unexpected x86 caller stack release")
        exact(X86_RESTORES)
    elif isa == "arm64":
        if int.from_bytes(instructions[pc], "little") & 0xFFC003FF == 0x910003FF:
            take()
        exact(ARM_RESTORES)
        post = int.from_bytes(take(), "little")
        require(post & 0xFFC07FFF == 0xA8C07BFD and 0 < (post >> 15) & 0x7F < 64,
                "unexpected ARM caller stack release")
        exact((bytes.fromhex("c0035fd6"),))
    else:
        exact(RV_RESTORES)
        adjust = int.from_bytes(take(), "little")
        require(adjust & 0xFF83 == 0x6101 and adjust & 0x007C != 0,
                f"unexpected RV caller stack release: {adjust:#x}")
        exact((bytes.fromhex("8280"),))
    return path


def check(objdump, artifact, target, image, pto_image, space_image):
    isa = target.split("-")[1]
    pto = check_pto(objdump, artifact, target, pto_image, digest(pto_image),
                    [0x13, 0] if isa == "riscv64" else [])
    space = check_space(objdump, artifact, target, space_image)
    callees = {int(pto["entry"], 16): "quic_pto_period", space["entry"]: "quic_space"}
    lines = subprocess.check_output([objdump, "-d", artifact], text=True).splitlines()
    entries = [int(m[1], 16) for line in lines if (m := LABEL.fullmatch(line)) and m[2] == SYMBOL]
    require(len(entries) == 1, "expected exactly one timer symbol")
    entry = entries[0]
    require(isa == "x86_64" or entry % 4 == 0, "misaligned executable timer placement")
    instructions, edges, nested, offsets = disassemble(objdump, artifact, isa, image, entry, callees)
    data, regions, relocations, boundary, page = ranges(objdump, artifact, target, image, entry)
    require(isa != "riscv64" or len(image) % 4 == 0, "unregistered RV fetch padding")
    protected = [(entry, image)]

    def site_info(edge):
        name, pc, encoding = edge
        continuation = pc + len(encoding)
        next_code = instructions[continuation]
        protected.extend([(pc, encoding), (continuation, next_code)])
        return {"symbol": name, "site": pc, "offset": pc - entry, "bytes": encoding.hex(),
                "continuation": continuation, "continuation_bytes": next_code.hex()}

    calls = []
    shared = max(pc + len(encoding) for name, pc, encoding in edges if name == "quic_on_loss_timer")
    for edge in edges:
        call = site_info(edge)
        move, address = ARGUMENT_SETUP[isa]
        address_pc = call["site"] - len(address)
        move_pc = address_pc - len(move)
        require(instructions.get(move_pc) == move and instructions.get(address_pc) == address,
                f"unexpected timer arguments at {call['site']:#x}")
        protected.extend([(move_pc, move), (address_pc, address)])
        call["arguments_site"] = move_pc
        call["arguments_bytes"] = (move + address).hex()
        tail = return_tail(isa, call["continuation"], shared, instructions)
        protected.extend(tail)
        call["return_tail"] = [{"site": pc, "bytes": code.hex()} for pc, code in tail]
        calls.append(call)
    inner = [site_info(edge) for edge in nested]
    pto_sites = {int(s["site"], 16) for s in pto["calls"] if s["caller"] == SYMBOL}
    space_sites = {space["entry"] + s["offset"] for s in space["calls"] if s["caller"] == SYMBOL}
    require(pto_sites == {s["site"] for s in inner if s["symbol"] == "quic_pto_period"},
            "PTO checker disagrees on timer's nested sites")
    require(space_sites == {s["site"] for s in inner if s["symbol"] == "quic_space"},
            "space checker disagrees on timer's nested sites")
    check_ranges(data, regions, relocations, protected, page)
    return {"entry": entry, "format": boundary, "page_size": page, "calls": calls,
            "retire_sites": offsets, "image": image.hex(), "nested": inner,
            "pto": int(pto["entry"], 16), "space": space["entry"]}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def lean_binding(results):
    lines = [
        "import Expected.QuicSetLossTimerLinked", "",
        "open Quic.SetLossTimer.Linked", "",
    ]
    for target, data in results.items():
        profile = f".{PROFILE[target]}"
        lines.extend([
            f'example : entry {profile} = {data["entry"]:#x} := by decide +kernel',
            f'example : image {profile} = {lean_bytes(data["image"])} := by decide +kernel',
            f'example : retireOffsets {profile} = {data["retire_sites"]} := by decide +kernel',
        ])
        for accessor, edges in [("incoming", data["calls"]), ("nested", data["nested"])]:
            rows = []
            for edge in edges:
                name = edge["symbol"]
                target = {"quic_space": "some .space", "quic_pto_period": "some .pto"}.get(name, "none")
                call = lean_bytes(edge["bytes"])
                continuation = lean_bytes(edge["continuation_bytes"])
                rows.append(f'  ⟨"{name}", {edge["offset"]:#x}, {call}, {continuation}, {target}⟩')
            lines.extend([f'example : {accessor} {profile} = [',
                          ",\n".join(rows), "] := by decide +kernel"])
        for callee in ("space", "pto"):
            lines.append(f'example : entry {profile} + calleeOffset {profile} .{callee} = '
                         f'{data[callee]:#x} := by decide +kernel')
        lines.append("")
    return "\n".join(lines)


def main():
    import argparse
    from contextlib import redirect_stdout
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("objdump", type=Path)
    parser.add_argument("--lean-binding", type=Path)
    args = parser.parse_args()
    trusted = args.root / "trusted"
    manifest = (trusted / "artifacts-1ecb697" / "runners.json").read_bytes()
    require(digest(manifest) == "c65cd9701927803794ef64e861f5cb1dcfa8be11c2116236a1224c592eaea5d0",
            "wrong registered development manifest")
    builds = json.loads(manifest)
    require(digest(args.objdump.read_bytes()) == builds["tools"]["llvm-objdump"], "wrong disassembler")
    results = {}
    for target, info in builds["artifacts"].items():
        isa = target.split("-")[1]
        artifact = args.root / info["path"]
        data = artifact.read_bytes()
        require(len(data) == info["size"] and digest(data) == info["sha256"], f"wrong artifact for {target}")
        timer = (trusted / "set-loss-timer-images-1ecb697" / f"{isa}.bin").read_bytes()
        pto = (trusted / "set-loss-timer-callee-pto-images-1ecb697" / f"{isa}.bin").read_bytes()
        space = trusted / "set-loss-timer-callee-space-images-1ecb697" / f"{isa}.bin"
        with redirect_stdout(sys.stderr):
            results[target] = check(args.objdump, artifact, target, timer, pto, space)
    require(results.keys() == PROFILE.keys(), "incomplete target roster")
    if args.lean_binding:
        args.lean_binding.write_text(lean_binding(results))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()

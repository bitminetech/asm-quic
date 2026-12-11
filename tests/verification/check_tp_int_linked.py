"""Bind the integer transport parameter encoder and its direct edges to sealed runners."""

from collections import Counter
from contextlib import redirect_stdout
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_linked_leaf import macho, module, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vlen_baseline_linked import check as check_vlen
from check_vput_baseline_linked import check as check_vput
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS


PROFILES = {"linux-x86_64", "linux-arm64", "linux-riscv64", "macos-x86_64",
            "macos-arm64", "windows-x86_64", "windows-arm64"}
SYMBOL = "quic_tp_int"
CALLEES = ("quic_vlen", "quic_vput", "quic_vput", "quic_vput")
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}
RET = {"x86_64": "retq", "arm64": "ret", "riscv64": "ret"}
RUNNER = Path(__file__).resolve().parents[1] / "runner"
sys.path.insert(0, str(RUNNER))
from check_rd24_linked import direct_target  # noqa: E402


def digest(data):
    return hashlib.sha256(data).hexdigest()


def disassemble(objdump, artifact, isa, image):
    lines = subprocess.check_output([objdump, "-d", artifact], text=True).splitlines()
    labels = {label[2]: int(label[1], 16) for line in lines if (label := LABEL.fullmatch(line))}
    entry = labels[SYMBOL]
    require(isa == "x86_64" or entry % 4 == 0, "misaligned encoder entry")
    require(all(sum(1 for line in lines if (label := LABEL.fullmatch(line)) and label[2] == symbol) == 1
                for symbol in (SYMBOL, "quic_tp_write", *set(CALLEES))), "ambiguous linked symbol")
    nested_entries = {labels[symbol]: symbol for symbol in CALLEES}
    caller = ""
    instructions, incoming, nested, widths, branches = {}, [], [], [], []
    reached = bytearray()
    for line in lines:
        if label := LABEL.fullmatch(line):
            caller = label[2]
            continue
        if not (record := INSTRUCTION.fullmatch(line)):
            continue
        site, raw, asm = int(record[1], 16), record[2].strip(), record[3].strip()
        raw = bytes.fromhex(raw) if " " in raw or isa == "x86_64" else int(raw, 16).to_bytes(len(raw) // 2, "little")
        instructions[site] = raw
        mnemonic, _, operands = asm.partition("\t")
        target = TARGET_ADDRESS.search(operands) if BRANCHES[isa].fullmatch(mnemonic) else None
        target = int(target[1], 16) if target else None
        inside = entry <= site < entry + len(image)
        if target is not None and not inside and entry <= target < entry + len(image):
            require(mnemonic == CALL[isa] and direct_target(isa, site, raw) == target == entry,
                    f"unexpected incoming edge at {site:#x}")
            incoming.append((caller, site))
        if inside:
            require(site == entry + len(reached), "gap in decoded integer transport parameter image")
            reached.extend(raw)
            widths.append(len(raw))
            if mnemonic == CALL[isa]:
                require(target == direct_target(isa, site, raw) and target in nested_entries,
                        f"unexpected nested call at {site:#x}")
                nested.append((nested_entries[target], site, target))
            elif BRANCHES[isa].fullmatch(mnemonic):
                require(target is not None and entry <= target < entry + len(image),
                        f"branch outside encoder body at {site:#x}")
                branches.append((site, target))
            elif mnemonic == RET[isa]:
                require(site + len(raw) == entry + len(image), "unexpected nonterminal return")
            else:
                require(mnemonic not in ("br", "blr", "jr", "jalr") and not mnemonic.startswith("ret"),
                        f"unexpected indirect transfer at {site:#x}")
    require(reached == image, "encoder bytes differ from the independently captured image")
    require(Counter(caller for caller, _ in incoming) == {"quic_tp_write": 6}, "unexpected caller roster")
    require(tuple(name for name, _, _ in nested) == CALLEES, "unexpected nested call roster")
    require(all(target in instructions for _, target in branches), "branch into an instruction")
    return entry, instructions, incoming, nested, widths


def container_ranges(objdump, artifact, target, image, entry):
    platform, isa = target.split("-")
    data = artifact.read_bytes()
    if platform == "macos":
        info = macho(artifact, image, SYMBOL, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "Mach-O symbol differs from disassembly")
        regions, relocations = macho_ranges(data, objdump, artifact)
        return regions, relocations, 16384 if isa == "arm64" else 4096
    with tempfile.TemporaryDirectory(prefix="tp-int-image-") as scratch:
        symbol = Path(scratch) / "tp-int.bin"
        symbol.write_bytes(image)
        if platform == "linux":
            elf = module(RUNNER / "check_put16_arm64_image.py", "tp_int_elf")
            elf.check(artifact, symbol, digest(image), SYMBOL, len(image), 0, len(image),
                      {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa])
            regions, relocations = elf_ranges(data, isa)
        else:
            pe = module(RUNNER / "check_put16_arm64_pe.py", "tp_int_pe")
            pe.check_image(artifact, symbol, digest(image), SYMBOL, {"x86_64": 0x8664, "arm64": 0xaa64}[isa])
            regions, relocations = pe_ranges(data)
    return regions, relocations, 4096


def check(objdump, artifact, target, image, width_image, writer_image):
    isa = target.split("-")[1]
    entry, instructions, incoming, nested, widths = disassemble(objdump, artifact, isa, image)
    regions, relocations, page = container_ranges(objdump, artifact, target, image, entry)
    protected = [(entry, image)]
    calls = []
    for caller, site in incoming:
        raw = instructions[site]
        continuation = site + len(raw)
        resume = instructions[continuation]
        protected.extend([(site, raw), (continuation, resume)])
        calls.append({"caller": caller, "site": hex(site), "bytes": raw.hex(),
                      "continuation": hex(continuation), "continuation_bytes": resume.hex()})
    check_ranges(artifact.read_bytes(), regions, relocations, protected, page)

    width = check_vlen(objdump, artifact, target, width_image, digest(width_image))
    writer = check_vput(objdump, artifact, target, writer_image, digest(writer_image),
                        [1, 0] if isa == "riscv64" else [])
    callees = {"quic_vlen": width, "quic_vput": writer}
    nested_sites = []
    for name, site, destination in nested:
        callee = callees[name]
        require(int(callee["entry"], 16) == destination, "nested call targets a different entry")
        edge = [record for record in callee["calls"]
                if record["caller"] == SYMBOL and int(record["site"], 16) == site]
        require(len(edge) == 1, "nested call is absent from the callee binding")
        nested_sites.append(dict(edge[0], target=hex(destination), callee=name))
    return {"entry": hex(entry), "image_sha256": digest(image), "instruction_widths": widths,
            "incoming": calls, "nested": nested_sites, "page_size": page,
            "vlen_image_sha256": digest(width_image), "vput_image_sha256": digest(writer_image)}


if __name__ == "__main__":
    root, manifest, objdump, images, width_images, writer_images = map(Path, sys.argv[1:])
    seal = json.loads(manifest.read_text())
    require(set(seal["artifacts"]) == PROFILES, "incorrect runner profile roster")
    require(digest(objdump.read_bytes()) == seal["tools"]["llvm-objdump"], "unsealed disassembler")
    bindings = {}
    for target, record in seal["artifacts"].items():
        artifact = root / record["path"]
        require(digest(artifact.read_bytes()) == record["sha256"], "unsealed runner")
        name = target.split("-")[1] + ".bin"
        with redirect_stdout(sys.stderr):
            bindings[target] = check(objdump, artifact, target, (images / name).read_bytes(),
                                     (width_images / name).read_bytes(), (writer_images / name).read_bytes())
        bindings[target]["artifact_sha256"] = record["sha256"]
    print(json.dumps(dict(source_commit=seal["source_commit"], profiles=bindings), indent=2))

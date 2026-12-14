"""Bind comparison wrappers, inherited returns and the same-build equal callee."""
import ast
from collections import Counter
import subprocess

from check_append_in_linked import call_target, jump_target, instruction_bytes
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS
from ci_modules import digest, require

CALLERS = {
    "quic_cid_is": {"quic_tp_read": 3},
    "quic_bytes_is": {"quic_cert_exts": 1, "quic_cert_spki": 3,
                      "quic_on_server_hello": 1, "quic_peer_id_ok": 1},
}


def extract(job, expected, prefix, isa):
    symbol = {"CidIs": "quic_cid_is", "BytesIs": "quic_bytes_is"}[prefix.split(".")[1]]
    code = f"import {expected}\n"
    systems = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
    for system in systems:
        model = f"{prefix}.registered"
        coords = f"{prefix}.linkedEntries"
        if isa != "riscv64":
            model = f"({model} .{system})"
            coords = f"({prefix}.OS.linkedEntries .{system})"
        starts = (f"({prefix}.rows.map (fun row => (row.1, row.2.2.len)))" if isa == "x86_64"
                  else f"((List.range ({model}.image.length / 4)).map fun i => (Nat.mul 4 i, 4))")
        code += (f'#eval IO.FS.writeBinFile "{system}.bin" ⟨{model}.image.toArray⟩\n'
                 f'#eval IO.FS.writeFile "{system}.txt" (reprStr '
                 f'({coords}.1.toNat, {coords}.2.toNat, {starts}))\n')
    src = job.out / "Wrapper.lean"
    src.write_text(code)
    job.run("lean", src)
    image = job.out / "linux.bin"
    require(all(digest(image) == digest(job.out / f"{s}.bin") for s in systems),
            "wrapper models differ across systems")
    return image, symbol, {s: ast.literal_eval((job.out / f"{s}.txt").read_text()) for s in systems}


def measure(objdump, path, target, symbol, image, registration):
    system, isa = target.split("-")
    start, callee, sites = registration
    end = start + len(image)
    code, symbols, calls, tails = {}, {}, [], []
    protected = [(start, image)]
    label = ""
    for line in subprocess.check_output([objdump, "-d", path], text=True).splitlines():
        if m := LABEL.fullmatch(line):
            label = m[2]
            symbols.setdefault(label, []).append(int(m[1], 16))
            continue
        if not (m := INSTRUCTION.fullmatch(line)):
            continue
        pc = int(m[1], 16)
        raw = instruction_bytes(m[2].strip(), isa)
        code[pc] = raw
        op, _, args = m[3].strip().partition("\t")
        if not BRANCHES[isa].fullmatch(op) or not (branch := TARGET_ADDRESS.search(args)):
            continue
        dest = int(branch[1], 16)
        if start <= pc < end:
            if start <= dest < end:
                require(any(start + off == dest for off, _ in sites), "wrong internal destination")
            else:
                require(jump_target(isa, pc, raw) == dest == callee, "unexpected wrapper exit")
                tails.append(dict(site=hex(pc), target=hex(dest), bytes=raw.hex()))
        elif start <= dest < end:
            require(call_target(isa, pc, raw) == dest == start, "unexpected wrapper entry")
            calls.append((label, pc, raw))

    require(symbols.get(symbol) == [start] and symbols.get("quic_equal") == [callee],
            "wrong linked wrapper or callee coordinates")
    actual = [(pc - start, len(raw)) for pc, raw in code.items() if start <= pc < end]
    require(actual == sites and b"".join(code[start + off] for off, _ in sites) == image,
            "wrapper instructions differ from model")
    require(len(tails) == 1 and Counter(c for c, _, _ in calls) == CALLERS[symbol],
            "wrong tail count or caller roster")
    incoming = []
    for caller, pc, raw in calls:
        resume = pc + len(raw)
        first = code[resume]
        second = code[resume + len(first)]
        protected.extend([(pc, raw), (resume, first), (resume + len(first), second)])
        incoming.append(dict(caller=caller, site=hex(pc), bytes=raw.hex(),
                             resume=hex(resume), continuation=(first + second).hex()))

    data = path.read_bytes()
    if system == "linux":
        ranges, fixups = elf_ranges(data, isa)
    elif system == "windows":
        ranges, fixups = pe_ranges(data)
    else:
        ranges, fixups = macho_ranges(data, objdump, path)
    check_ranges(data, ranges, fixups, protected, 16384 if target == "macos-arm64" else 4096)
    return dict(entry=hex(start), calls=incoming, tail=tails[0], retire_sites=sites,
                format={"linux": "ELF", "windows": "PE", "macos": "Mach-O"}[system])


def check(args, manifest, image, symbol, registrations):
    placements = {}
    for target, info in manifest["artifacts"].items():
        path = args.artifact_root / info["path"]
        placement = measure(args.objdump, path, target, symbol, image.read_bytes(),
                            registrations[target.split("-")[0]])
        placements[target] = dict(placement, image_sha256=digest(image))
    return placements


def check_callee(wrapper, callee):
    """Require both independently checked records for the same linked runner."""
    placement = wrapper["placement"]
    tail = placement["tail"]
    require(callee["function"] == "quic_equal" and callee["proof"] == "equal" and
            all(wrapper[k] == callee[k] for k in ("isa", "os", "artifact_sha256", "source_commit")) and
            tail["target"] == callee["linked_entry"], "wrong comparison callee")
    matches = [edge for edge in callee["placement"]["tails"] if edge["caller"] == wrapper["function"]]
    require(len(matches) == 1 and bytes(matches[0]["call"]).hex() == tail["bytes"] and
            int(tail["site"], 16) == int(tail["target"], 16) + matches[0]["offset"],
            "wrapper and callee disagree on the tail instruction")

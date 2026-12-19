"""Bind the ETHLIB ALPN membership proof to both linked TLS callers."""
import ast
from hashlib import sha256
import subprocess

from check_elicit_baseline import PROFILE
from check_may_elicit_linked import direct_target, encoded_bytes, image_at
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS
from ci_modules import require

SYMBOL = "quic_alpn_libp2p"
MODELS = {
    "x86_64": ("X86_64", "X86_64", "image"),
    "arm64": ("ARM64", "ARM64", "image"),
    "riscv64": ("RISCV64", "RISCV64", "bytes.map UInt8.ofBitVec"),
}
IMAGES = {
    "arm64": "4b6b5fa765daa108222175bb50af14a163b68582fa57681a3fee7dcd1560951a",
    "x86_64": "758e319d3cc1c3905dfe3f389b4b0c031035d120cce4a229f934bbc29305820e",
    "riscv64": "2e61706d65d359c6806321e0b754b5fa405720e716c45706f0bb5738f1e66f00",
}
# Each digest covers the 32 preceding instructions, call and first continuation.
CALLERS = ("quic_on_ee", "quic_on_client_hello")
ADAPTERS = {
    "arm64": ("d8ab018845312b4cbf2d87caac05b60229cd347ad6f4b3dfdbd494fafc9a5f87",
              "364edef547eca8252a069bd882a1b621f97b3b637f8f94ad0ce176d340f18984"),
    "x86_64": ("45c836d83affc5d32a82ebf13d06053c7dbe2880d01e59fd82841a5f213eb5e6",
               "2ec42dd235fba6d5f0c5a2e81d52a4c9fae99969534229c33b1bc7acac36cdd0"),
    "riscv64": ("1d94d25ac08f22a883c0fcee31a1b839e63da135a227e04349d2d92f40c77ec4",
                "ef12e42e82029307adf2abcb27e281e4f0e5068ce473d8ae89adc39b1c3ead00"),
}


def extract(job, expected, prefix, isa):
    image = job.out / "ALPN.bin"
    source = job.out / "ALPN.lean"
    targets = {t: p for t, p in PROFILE.items() if t.endswith("-" + isa)}
    offsets = "((List.range words.length).map (· * 4))" if isa == "arm64" else "offsets"
    with source.open("w") as f:
        f.write(f"import {expected}\nopen Quic.AlpnLibp2p {prefix}\n")
        f.write(f'def modeledBytes : List UInt8 := {MODELS[isa][2]}\n'
                f'#eval IO.FS.writeBinFile "{image.name}" ⟨modeledBytes.toArray⟩\n')
        for target, profile in targets.items():
            model = "registered" if isa == "riscv64" else f"(registered .{target.split('-')[0]})"
            f.write(f'example : {model}.image = modeledBytes := rfl\n'
                    f'#eval IO.FS.writeFile "ALPN-{target}" (reprStr ('
                    f'(linkedEntry .{profile}).toNat, (linkedCall .{profile} .encryptedExtensions).toNat, '
                    f'(linkedCall .{profile} .clientHello).toNat, {offsets}))\n')
    job.run("lean", source)
    return image, {t: ast.literal_eval((job.out / f"ALPN-{t}").read_text()) for t in targets}


def linked(objdump, runner, target, model, registration):
    system, isa = target.split("-")
    entry, ee, hello, offsets = registration
    size = len(model) - (2 if isa == "riscv64" else 0)
    require(isa == "x86_64" or entry % 4 == 0, "misaligned ALPN entry")
    starts = {entry + off for off in offsets}
    insns, names, entries, calls = {}, {}, [], []
    name = ""
    for line in subprocess.check_output([objdump, "-d", runner], text=True).splitlines():
        if label := LABEL.fullmatch(line):
            name = label[2]
            if name == SYMBOL:
                entries.append(int(label[1], 16))
            continue
        if not (record := INSTRUCTION.fullmatch(line)):
            continue
        pc = int(record[1], 16)
        bits = record[2].strip()
        raw = bytes.fromhex(bits) if " " in bits else encoded_bytes(bits, isa)
        insns[pc], names[pc] = raw, name
        mnemonic, _, operands = record[3].strip().partition("\t")
        inside = entry <= pc < entry + size
        if inside:
            require(mnemonic not in {"callq", "call", "bl", "blr", "jal", "jalr", "ecall",
                                     "svc", "syscall", "jmpq", "br", "jr"}, "unexpected ALPN transfer")
        if not BRANCHES[isa].fullmatch(mnemonic):
            continue
        dest = TARGET_ADDRESS.search(operands)
        if inside:
            require(dest and int(dest[1], 16) in starts, "ALPN branch escapes modeled sites")
        elif dest and entry <= int(dest[1], 16) < entry + len(model):
            require(mnemonic == {"arm64": "bl", "x86_64": "callq", "riscv64": "jal"}[isa] and
                    int(dest[1], 16) == direct_target(isa, pc, raw) == entry, "invalid ALPN call")
            calls.append((name, pc))
    require(entries == [entry] and calls == list(zip(CALLERS, (ee, hello))), "wrong ALPN call sites")
    require([pc - entry for pc in insns if entry <= pc < entry + size] == offsets,
            "ALPN instruction partition differs from Lean")
    require(image_at(insns, entry, size) == model[:size], "ALPN image differs from Lean")
    if isa == "riscv64":
        require(insns[entry + size][:2] == model[size:] == b"\x13\x00", "wrong RV64 fetch padding")
    protected = [(entry, model)]
    edges = []
    for (caller, pc), pin in zip(calls, ADAPTERS[isa], strict=True):
        resume = pc + len(insns[pc])
        setup = sorted(i for i in insns if i < pc and names[i] == caller)[-32:]
        require(len(setup) == 32 and names[resume] == caller, "incomplete ALPN adapter")
        raw = b"".join(insns[i] for i in setup + [pc, resume])
        require(setup[0] + len(raw) == resume + len(insns[resume]) and sha256(raw).hexdigest() == pin,
                "changed ALPN adapter bytes")
        protected.append((setup[0], raw))
        edges.append(dict(caller=caller, site=hex(pc), bytes=insns[pc].hex(), continuation=hex(resume),
                          continuation_bytes=insns[resume].hex(), adapter_sha256=pin))
    data = runner.read_bytes()
    if system == "linux":
        regions, relocations = elf_ranges(data, isa)
    elif system == "windows":
        regions, relocations = pe_ranges(data)
    else:
        regions, relocations = macho_ranges(data, objdump, runner)
    check_ranges(data, regions, relocations, protected, 16384 if target == "macos-arm64" else 4096)
    return dict(entry=hex(entry), calls=edges, retire_sites=offsets, image_sha256=IMAGES[isa],
                format={"linux": "ELF", "windows": "PE", "macos": "Mach-O"}[system])


def check(args, manifest, image, registrations):
    model = image.read_bytes()
    require(sha256(model).hexdigest() == IMAGES[args.isa], "ALPN model digest differs")
    return {target: linked(args.objdump, args.artifact_root / info["path"], target, model, registrations[target])
            for target, info in manifest["artifacts"].items()}

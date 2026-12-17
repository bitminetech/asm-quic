"""Execute linked close loops, using real Linux sockets or controlled native providers."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def run(target, image, llvm, *emulator):
    os, isa = target.split("-")
    arm = isa == "arm64"
    rv = isa == "riscv64"
    arch = "aarch64" if arm else isa
    text = subprocess.check_output([Path(llvm) / "llvm-objdump", "-d", image], text=True)
    symbols = {name: int(pc, 16) for pc, name in re.findall(r"^([0-9a-f]+) <(\w+)>:", text, re.M)}
    code = {}
    for line in text.splitlines():
        hit = re.fullmatch(r"\s*([0-9a-f]+): ([0-9a-f ]+)\t(\w+).*", line)
        if hit:
            raw = bytes.fromhex(hit[2])
            code[int(hit[1], 16)] = (raw if isa == "x86_64" else raw[::-1], hit[3])
    blocks = {}

    def copy(name, pc, last):
        data = bytearray()
        while len(data) < 512:
            raw, op = code[pc + len(data)]
            data.extend(raw)
            if op == last:
                blocks[pc] = f".globl {name}\n{name}:\n.byte " + ",".join(map(str, data))
                return
        raise ValueError(f"no {last} in {name}")

    copy("quic_shell_close", symbols[("_" if os == "macos" else "") + "quic_shell_close"],
         "retq" if isa == "x86_64" else "ret")
    if os == "windows":
        slots = (0x14001ec18, 0x14001ebf0) if arm else (0x140021bb0, 0x140021b88)
        for name, slot, provider in zip(("closesocket", "WSACleanup"), slots,
                                        ("provider_close", "provider_cleanup")):
            copy(name, symbols[name], "br" if arm else "jmpq")
            blocks[slot] = ".quad " + provider
    if os == "macos":
        indirect = subprocess.check_output([Path(llvm) / "llvm-objdump", "--macho",
                                            "--indirect-symbols", image], text=True)
        stub, slot = [int(a, 16) for a in re.findall(r"^0x([0-9a-f]+)\s+\d+\s+_close$", indirect, re.M)]
        copy("close_stub", stub, "br" if arm else "jmpq")
        blocks[slot] = ".quad provider_close"
    base = min(blocks) & ~4095
    boot = ("bl run\nmov x8, #93\nsvc #0" if arm else
            "call run\nli a7, 93\necall" if rv else
            "call run\nmov %eax, %edi\nmov $60, %eax\nsyscall")
    with tempfile.TemporaryDirectory() as tmp:
        asm, test = Path(tmp) / "close.s", Path(tmp) / "test"
        asm.write_text('.section .text.close,"ax"\n.p2align 12\n' +
                       "".join(f".org {pc-base}\n{body}\n" for pc, body in sorted(blocks.items())) +
                       ".text\n.globl _start\n_start:\n" + boot + "\n")
        subprocess.run([Path(llvm) / "clang", f"--target={arch}-linux-gnu", "-O2", "-Wall", "-Wextra",
                        "-Werror", "-ffreestanding", "-fno-builtin", "-nostdlib", "-static",
                        "-fuse-ld=lld", "-Wl,-e,_start", "-DTEST_" + os.upper(),
                        *(["-ffixed-x18"] if arm else []), *(["-mno-relax"] if rv else []), asm,
                        Path(__file__).with_name("shell_close_vectors.c"), "-o", test], check=True)
        subprocess.run([*emulator, test], check=True)
    print(f"{target} linked close vectors passed")


if __name__ == "__main__":
    run(*sys.argv[1:])

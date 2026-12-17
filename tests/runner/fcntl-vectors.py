"""Run the unmodified linked wrapper and Mach-O stub with a test provider."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def run(isa, image, llvm, *emulator):
    arch = {"arm64": "aarch64", "x86_64": "x86_64"}[isa]
    arm = isa == "arm64"
    text = subprocess.check_output([Path(llvm) / "llvm-objdump", "-d", image], text=True)
    symbols = subprocess.check_output([Path(llvm) / "llvm-objdump", "--macho",
                                       "--indirect-symbols", image], text=True)
    stub, slot = [int(a, 16) for a in re.findall(r"^0x([0-9a-f]+)\s+\d+\s+_fcntl$", symbols, re.M)]
    entry = int(re.search(r"^([0-9a-f]+) <quic_shell_fcntl>:", text, re.M)[1], 16)
    records = {}
    for start, name in [(entry, "quic_shell_fcntl"), (stub, "native_stub")]:
        match = re.search(rf"^{start:x}:", text, re.M)
        if not match:
            raise ValueError(f"missing {name}")
        end = ("ret" if arm else "retq") if name.startswith("quic_") else ("br" if arm else "jmpq")
        data = bytearray()
        for line in text[match.start():].splitlines():
            ins = re.fullmatch(r"([0-9a-f]+): ([0-9a-f ]+)\t(\w+).*", line)
            if not ins or int(ins[1], 16) != start + len(data):
                raise ValueError(f"bad instruction in {name}")
            raw = bytes.fromhex(ins[2])
            data.extend(raw[::-1] if arm else raw)
            if ins[3] == end:
                break
        else:
            raise ValueError(f"no {end} in {name}")
        records[start] = f".globl {name}\n{name}:\n.byte " + ",".join(map(str, data))
    # Preserve both displacements and the low 12 bits used by ADRP.
    base = min(records) & ~4095
    records[slot] = ".quad native_provider"
    provider = ("""
native_provider:
    ldr x2, [sp]
    b respond
""" if arm else """
native_provider:
    movzbl %al, %ecx
    jmp respond
""")
    with tempfile.TemporaryDirectory() as work:
        asm = Path(work) / "vectors.s"
        test = Path(work) / "vectors"
        boot = ("bl run\nmov x8, #93\nsvc #0" if arm else
                "call run\nmov %eax, %edi\nmov $60, %eax\nsyscall")
        asm.write_text('.section .text.macos,"ax"\n.p2align 12\n' +
                       "".join(f".org {pos-base}\n{data}\n" for pos, data in sorted(records.items())) +
                       ".text\n.globl _start\n_start:\n" + boot + "\n" + provider)
        subprocess.run([Path(llvm) / "clang", f"--target={arch}-linux-gnu", "-O2", "-Wall",
                        "-Wextra", "-Werror", "-fno-builtin", "-ffreestanding", "-nostdlib", "-static",
                        "-fuse-ld=lld", "-Wl,-e,_start", *(["-ffixed-x18"] if arm else []),
                        asm, Path(__file__).with_name("fcntl_vectors.c"), "-o", test], check=True)
        subprocess.run([*emulator, test], check=True)
    print(f"{isa} macOS linked fcntl vectors passed (12 cases)")


if __name__ == "__main__":
    run(*sys.argv[1:])

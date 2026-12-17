"""Run the unmodified linked wrapper and thunk bytes with test IAT entries."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def run(isa, image, llvm, *emulator):
    arch = {"arm64": "aarch64", "x86_64": "x86_64"}[isa]
    arm = isa == "arm64"
    text = subprocess.check_output([Path(llvm) / "llvm-objdump", "-d", image], text=True)
    names = ["quic_shell_wsa_start", "quic_shell_no_connreset", "WSAStartup", "WSAIoctl",
             "quic_shell_now", "QueryPerformanceCounter", "QueryPerformanceFrequency"]
    records = {}
    for name in names:
        match = re.search(rf"^([0-9a-f]+) <{name}>:\n", text, re.M)
        if not match:
            raise ValueError(f"missing {name}")
        start = int(match[1], 16)
        end = ("ret" if arm else "retq") if name.startswith("quic_") else ("br" if arm else "jmpq")
        data = bytearray()
        for line in text[match.end():].splitlines():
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
    # Keep the PE page offset and relative displacement of every import slot.
    base = min(records) & ~4095
    slots = (0x14001ec08, 0x14001ebf8) if arm else (0x140021ba0, 0x140021b90)
    slots += (0x14001ebb8, 0x14001ebc0) if arm else (0x140021b50, 0x140021b58)
    for slot, name in zip(slots, ["startup", "control", "counter", "frequency"]):
        records[slot] = ".quad " + name
    with tempfile.TemporaryDirectory() as work:
        asm = Path(work) / "vectors.s"
        test = Path(work) / "vectors"
        boot = ("bl run\nmov x8, #93\nsvc #0" if arm else
                "call run\nmov %eax, %edi\nmov $60, %eax\nsyscall")
        asm.write_text('.section .text.windows,"ax"\n.p2align 12\n' +
                       "".join(f".org {pos-base}\n{data}\n" for pos, data in sorted(records.items())) +
                       ".text\n.globl _start\n_start:\n" + boot + "\n")
        subprocess.run([Path(llvm) / "clang", f"--target={arch}-linux-gnu", "-O2", "-Wall",
                        "-Wextra", "-Werror", "-fno-builtin", "-ffreestanding", "-nostdlib", "-static",
                        "-fuse-ld=lld", "-Wl,-e,_start", *(["-ffixed-x18"] if arm else []),
                        asm, Path(__file__).with_name("winsock_vectors.c"), "-o", test], check=True)
        subprocess.run([*emulator, test], check=True)
    print(f"{isa} Windows linked helper vectors passed (6 startup, 8 ioctl, 10 clock)")


if __name__ == "__main__":
    run(*sys.argv[1:])

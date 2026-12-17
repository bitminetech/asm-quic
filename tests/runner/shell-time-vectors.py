"""Exercise linked shell adapters and inject short reads and failures on Linux."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def run(target, image, llvm, *emulator, udp=False, bind=False):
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

    def copy(name, pc, last, returns=1):
        data = bytearray()
        while len(data) < (1024 if bind else 512):
            raw, op = code[pc + len(data)]
            data.extend(raw)
            if op == last:
                returns -= 1
            if not returns:
                blocks[pc] = f".globl {name}\n{name}:\n.byte " + ",".join(map(str, data))
                return
        raise ValueError(f"no {last} in {name}")

    routines = ("send", "receive") if udp else ("wait", "clock")
    if bind:
        routines = ("bind",)
    for fn in routines:
        name = ("_" if os == "macos" else "") + "quic_shell_" + fn
        copy("quic_shell_" + fn, symbols[name], "retq" if isa == "x86_64" else "ret")
    if bind and os == "linux":
        copy("quic_shell_close", symbols["quic_shell_close"], "retq" if isa == "x86_64" else "ret")
    if udp or bind:
        for fn in ("quic_shell_sockaddr", "quic_shell_address"):
            copy(fn, symbols[fn], "retq" if isa == "x86_64" else "ret", returns=2)
    if os == "windows":
        if bind:
            for fn in ("quic_shell_wsa_start", "quic_shell_no_connreset"):
                copy(fn, symbols[fn], "ret" if arm else "retq")
        elif not udp:
            copy("quic_shell_now", symbols["quic_shell_now"], "ret" if arm else "retq")
        windows = ("WSAStartup", "socket", "ioctlsocket", "WSAIoctl", "setsockopt", "bind",
                   "getsockname", "closesocket", "WSACleanup")
        for name in (windows if bind else ("sendto", "recvfrom") if udp else
                     ("Sleep", "QueryPerformanceCounter", "QueryPerformanceFrequency", "WSAPoll",
                      "GetSystemTimeAsFileTime", "BCryptGenRandom")):
            pc = symbols[name]
            copy(name, pc, "br" if arm else "jmpq")
            if arm:
                adrp = int.from_bytes(code[pc][0], "little")
                pages = ((adrp >> 29) & 3) | (((adrp >> 5) & 0x7ffff) << 2)
                pages -= (pages >> 20) << 21
                disp = ((int.from_bytes(code[pc + 4][0], "little") >> 10) & 4095) * 8
                slot = (pc & ~4095) + pages * 4096 + disp
            else:
                slot = pc + 6 + int.from_bytes(code[pc][0][2:], "little", signed=True)
            blocks[slot] = ".quad provider_" + name
    if os == "macos":
        indirect = subprocess.check_output([Path(llvm) / "llvm-objdump", "--macho",
                                            "--indirect-symbols", image], text=True)
        if bind:
            copy("quic_shell_fcntl", symbols["quic_shell_fcntl"], "ret" if arm else "retq")
        darwin = ("socket", "fcntl", "setsockopt", "bind", "getsockname", "close")
        for name in (darwin if bind else ("sendto", "recvfrom") if udp else
                     ("clock_gettime_nsec_np", "getentropy", "poll")):
            stub, slot = [int(a, 16) for a in re.findall(
                rf"^0x([0-9a-f]+)\s+\d+\s+_{name}$", indirect, re.M)]
            copy(name, stub, "br" if arm else "jmpq")
            blocks[slot] = ".quad provider_" + name
    suite = "bind" if bind else "udp" if udp else "time"
    base = min(blocks) & ~4095
    boot = ("bl run\nmov x8, #93\nsvc #0" if arm else
            "call run\nli a7, 93\necall" if rv else
            "call run\nmov %eax, %edi\nmov $60, %eax\nsyscall")
    if bind and arm and os == "macos":
        boot += "\nprovider_fcntl:\nldr x2, [sp]\nb check_fcntl"
    with tempfile.TemporaryDirectory() as tmp:
        asm, test = Path(tmp) / "time.s", Path(tmp) / "test"
        asm.write_text('.section .text.time,"ax"\n.p2align 12\n' +
                       "".join(f".org {pc-base}\n{body}\n" for pc, body in sorted(blocks.items())) +
                       ".text\n.globl _start\n_start:\n" + boot + "\n")
        command = [Path(llvm) / "clang", f"--target={arch}-linux-gnu", "-O2", "-Wall", "-Wextra",
                        "-Werror", "-ffreestanding", "-fno-builtin", "-nostdlib", "-static",
                        "-fuse-ld=lld", "-Wl,-e,_start", "-DTEST_" + os.upper(),
                        *(["-ffixed-x18"] if arm else []), *(["-mno-relax"] if rv else []), asm,
                        Path(__file__).with_name(f"shell_{suite}_vectors.c"), "-o", test]
        subprocess.run(command, check=True)
        subprocess.run([*emulator, test], check=True, timeout=30)
        if os == "linux":
            # Separate fault-injection build. Use the same assembly bodies
            # with a synchronous provider at each kernel boundary.
            root = Path(__file__).resolve().parents[2]
            shell = (root / "asm/shell/linux" / isa / "shell.s").read_text()
            begin = shell.index(".set SB_SA" if bind else ".set SS_SA" if udp else ".set SW_FDS")
            last = "END_FUNCTION quic_shell_" + routines[-1]
            end = shell.index(last, begin) + len(last)
            body = shell[begin:end] + "\n"
            pre = shell[:shell.index("LOCAL_FUNCTION quic_shell_sockaddr")]
            if udp or bind:
                pre += shell[shell.index("LOCAL_FUNCTION quic_shell_sockaddr"):
                             shell.index("END_FUNCTION quic_shell_address") + len("END_FUNCTION quic_shell_address")] + "\n"
            call = "bl" if arm else "call"
            body = re.sub(r"SYSCALL SYS_(\w+)", rf"{call} provider_\1", body)
            if isa == "x86_64":
                # SysV uses rcx for the fourth argument. Linux syscalls use r10.
                body = body.replace("call provider_", "mov %r10, %rcx\n    call provider_")
            asm.write_text(pre + body + ".text\n.globl _start\n_start:\n" + boot + "\n")
            subprocess.run(command + ["-DTEST_PROVIDER", "-I", root / "include",
                                      "-I", root / "platform/linux"], check=True)
            subprocess.run([*emulator, test], check=True, timeout=30)
    print(f"{target} linked {suite} vectors passed")


if __name__ == "__main__":
    udp = sys.argv[1] == "--udp"
    bind = sys.argv[1] == "--bind"
    run(*sys.argv[2 if udp or bind else 1:], udp=udp, bind=bind)

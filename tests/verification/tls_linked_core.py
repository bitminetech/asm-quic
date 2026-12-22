"""Stage checked TLS and SHA-256 core slices at their original relative addresses."""

import hashlib
import re
import subprocess

from check_registered_leaves import check_ranges, ranges
from ci_modules import require


def tls_images(llvm, runner, target):
    isa = target.split("-")[1]
    text = subprocess.check_output([llvm / "llvm-objdump", "-d", runner], text=True)

    def address(symbol):
        matches = re.findall(rf"^([0-9a-f]+) <{symbol}>:", text, re.M)
        require(len(matches) == 1, f"missing unique {symbol}")
        return int(matches[0], 16)

    entry = address("quic_tls_hash")
    child = address("_crypto_sha256" if target.startswith("macos-") else "crypto_sha256")
    size = {"arm64": 68, "x86_64": 48, "riscv64": 80}[isa]
    sha_size = {"arm64": 896, "x86_64": 1200, "riscv64": 1344}[isa]
    pins = {
        "linux-x86_64": "4931859f7bf4f50b24bf63dbd54965600e17ea111d1537f6ebd5fc3e0e9ae383",
        "windows-x86_64": "32d1bcd78b5885af75d2d39f85f3497e67796084a0e8781dddb99503ab977a73",
        "macos-x86_64": "4931859f7bf4f50b24bf63dbd54965600e17ea111d1537f6ebd5fc3e0e9ae383",
        "linux-arm64": "3cca027f474c2d050587b2d5349bd50c802b30809026190e8d82830b5ebdb09f",
        "windows-arm64": "92145db44605bb5d590e2cb3319eb0aafbacfa3eae85bea55a4968540b5b6601",
        "macos-arm64": "3cca027f474c2d050587b2d5349bd50c802b30809026190e8d82830b5ebdb09f",
        "linux-riscv64": "491d101a0bfc54d7e7576a295bc3011b3ebdca966faf0f32a546827a74d25478",
        "arm64": "8c341cfdb8ad9f28a3c84008c8993ba79f1059ac316539aee04885fcbb174744",
        "x86_64": "b022387787ecadcf7a4b1bdd10decabaa2cabff7ccfa158e2b24d5f1775a3a31",
        "riscv64": "fedb577802d60a6a606fff69f6c51e418af8dcd7b35f114f3712f3601bde19d8",
    }
    raw = runner.read_bytes()
    prefix = {"x86_64": b"\x53\x55\x41\x54", "arm64": b"\xfd\x7b\xba\xa9",
                                "riscv64": b"\x59\x71\x06\xe0"}[isa]
    found = [m.start() for m in re.finditer(re.escape(prefix), raw)
             if hashlib.sha256(raw[m.start():m.start()+size]).hexdigest() == pins[target]]
    require(len(found) == 1, "expected a unique reviewed TLS hash wrapper")
    wrapper = raw[found[0]:found[0]+size]
    data, regions, relocs, _, page = ranges(llvm / "llvm-objdump", runner, target,
                                            wrapper[:70], entry, symbol="quic_tls_hash")
    offset, = [off + child - base for base, span, off, flags, _ in regions
               if base <= child and child + sha_size <= base + span and flags == "rx"]
    sha = data[offset:offset + sha_size]
    require(hashlib.sha256(sha).hexdigest() == pins[isa], "unexpected SHA-256 code or constants")
    check_ranges(data, regions, relocs, [(entry, wrapper), (child, sha)], page)
    return address, [(entry, "quic_tls_hash", wrapper), (child, "crypto_sha256", sha)]


def stage(path, chunks):
    lines = [".text", ".balign 16"]
    end = None
    for address, symbol, data in sorted(chunks):
        if end is not None:
            gap = address - end
            require(0 <= gap <= 1048576, "unexpected linked distance")
            lines.append(f".zero {gap}")
        (path / (symbol + ".bin")).write_bytes(data)
        lines.extend([f".globl {symbol}", f"{symbol}:", f'.incbin "{symbol}.bin"'])
        end = address + len(data)
    (path / "core.s").write_text("\n".join(lines) + "\n")

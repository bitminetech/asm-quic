"""Run the Lean records against one linked core text slice on Linux.

Use only with trusted runners. This tests the portable core ABI, including
the nested calls. Native loader and caller checks belong to ci_replay.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import re

from check_registered_leaves import check_ranges, ranges
from ci_modules import require



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicTlsHashReferenceVectors.lean output")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    text = subprocess.check_output([llvm / "llvm-objdump", "-d", args.runner], text=True)

    def address(symbol):
        matches = re.findall(rf"^([0-9a-f]+) <{symbol}>:", text, re.M)
        require(len(matches) == 1, f"missing unique {symbol}")
        return int(matches[0], 16)

    entry = address("quic_tls_hash")
    child = address("_crypto_sha256" if args.target.startswith("macos-") else "crypto_sha256")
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
    raw = args.runner.read_bytes()
    found = [i for i in range(len(raw) - size + 1)
             if raw[i:i+4] == {"x86_64": b"\x53\x55\x41\x54", "arm64": b"\xfd\x7b\xba\xa9",
                                "riscv64": b"\x59\x71\x06\xe0"}[isa]
             and hashlib.sha256(raw[i:i+size]).hexdigest() == pins[args.target]]
    require(len(found) == 1, "expected a unique reviewed TLS hash wrapper")
    wrapper = raw[found[0]:found[0]+size]
    data, regions, relocs, _, page = ranges(llvm / "llvm-objdump", args.runner, args.target,
                                            wrapper[:70], entry, symbol="quic_tls_hash")
    offset, = [off + child - base for base, span, off, flags, _ in regions
               if base <= child and child + sha_size <= base + span and flags == "rx"]
    sha = data[offset:offset + sha_size]
    require(hashlib.sha256(sha).hexdigest() == pins[isa], "unexpected SHA-256 code or constants")
    check_ranges(data, regions, relocs, [(entry, wrapper), (child, sha)], page)
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "d24ff47c7152ecd1dd6e6f4a8b88d1e124529e8a4409d0395a6989c6b9df1184",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        (path / "wrapper.bin").write_bytes(wrapper)
        (path / "sha.bin").write_bytes(sha)
        # Keep both linked addresses relative to one origin without copying intervening text.
        chunks = sorted([(entry, "wrapper", wrapper), (child, "sha", sha)])
        gap = chunks[1][0] - chunks[0][0] - len(chunks[0][2])
        require(0 <= gap <= 1048576, "unexpected linked distance")
        lines = [".text", ".balign 16", ".globl quic_tls_hash"]
        for pos, (_, name, _) in enumerate(chunks):
            if pos:
                lines.append(f".zero {gap}")
            if name == "wrapper":
                lines.append("quic_tls_hash:")
            lines.append(f'.incbin "{name}.bin"')
        (path / "core.s").write_text("\n".join(lines) + "\n")
        subprocess.run(["sh", HERE / "check_tls_hash_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_tls_hash and crypto_sha256, 426 vectors twice")


if __name__ == "__main__":
    main()

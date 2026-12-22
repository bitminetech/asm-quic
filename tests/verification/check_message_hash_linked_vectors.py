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
from check_registered_leaves import check_ranges, ranges
from tls_linked_core import stage, tls_images
from ci_modules import require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicMessageHashReferenceVectors.lean output")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    address, chunks = tls_images(llvm, args.runner, args.target)
    pc = address("quic_message_hash")
    size, pin = {
        "x86_64": (150, "b2bee4e79582c734a4d88c409cf2245cdf1eee0a191a7630d1959312e2fca186"),
        "arm64": (200, "9439d3ec4fce3fe806afa810ecce436a45f4a4ab58480c0ea13f312b29c015f8"),
        "riscv64": (180, "7bc08db5627f0ff1ddf496eb462b74b3a5fbd0ea1b01df23877e5352638d3e39"),
    }[isa]
    entry, _, wrapper = chunks[0]
    data, regions, relocs, _, page = ranges(llvm / "llvm-objdump", args.runner, args.target,
                                            wrapper[:70], entry, symbol="quic_tls_hash")
    offset, = [off + pc - base for base, span, off, flags, _ in regions
               if base <= pc and pc + size <= base + span and flags == "rx"]
    message = data[offset:offset + size]
    require(hashlib.sha256(message).hexdigest() == pin, "wrong message_hash fetch bytes")
    ranges(llvm / "llvm-objdump", args.runner, args.target, message[:178] if isa == "riscv64" else message,
           pc, symbol="quic_message_hash")
    check_ranges(data, regions, relocs, [(pc, message)], page)
    chunks.append((pc, "quic_message_hash", message))
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "9bcc5387268bc6d52e261bddcd7cf976b8871353ede3605abc80a5990d79f976",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_message_hash_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_message_hash with TLS hash and SHA-256, 426 vectors twice")


if __name__ == "__main__":
    main()

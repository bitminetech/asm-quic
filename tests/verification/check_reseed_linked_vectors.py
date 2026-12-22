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
    parser.add_argument("reference", type=Path, help="QuicReseedReferenceVectors.lean output")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    address, chunks = tls_images(llvm, args.runner, args.target)
    pc = address("quic_reseed")
    size = {"x86_64": 162, "arm64": 132, "riscv64": 132}[isa]
    pin = {
        "linux-x86_64": "ba7b6756894fe6f1bb25ba33a1bcd6823bf3398fb7c86667cf5ba2785fd5fd27",
        "macos-x86_64": "ba7b6756894fe6f1bb25ba33a1bcd6823bf3398fb7c86667cf5ba2785fd5fd27",
        "windows-x86_64": "cdb78d6aa7a1bc3687ea775d2ae777444488815dff7742f735ca16d571799ed6",
        "linux-arm64": "e8f9ef3c83bf2c6a6a8ca186deb6fd7e5e4ab3c175f7947794a87d7ea9059eb1",
        "macos-arm64": "e8f9ef3c83bf2c6a6a8ca186deb6fd7e5e4ab3c175f7947794a87d7ea9059eb1",
        "windows-arm64": "c1e6972c681f962b92936157f073842f9877349fc2dc25ae2d802eddff098ccc",
        "linux-riscv64": "8ca50ca313b2254ff6813ce1c58dd89ed4e1843a3fe892828c6695c39198f7d0",
    }[args.target]
    entry, _, wrapper = chunks[0]
    data, regions, relocs, _, page = ranges(llvm / "llvm-objdump", args.runner, args.target,
                                            wrapper[:70], entry, symbol="quic_tls_hash")
    offset, = [off + pc - base for base, span, off, flags, _ in regions
               if base <= pc and pc + size <= base + span and flags == "rx"]
    message = data[offset:offset + size]
    require(hashlib.sha256(message).hexdigest() == pin, "wrong reseed fetch bytes")
    ranges(llvm / "llvm-objdump", args.runner, args.target, message,
           pc, symbol="quic_reseed")
    check_ranges(data, regions, relocs, [(pc, message)], page)
    chunks = [(pc, "quic_reseed", message), chunks[1]]
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "d2324101a48244f87abb0dad44263bc00281d60694b35381d0a8d0e81d5629f7",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_reseed_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_reseed with SHA-256, 576 vectors twice")


if __name__ == "__main__":
    main()

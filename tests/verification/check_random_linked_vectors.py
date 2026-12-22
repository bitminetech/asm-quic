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
from check_copy_linked import IMAGE_DIGEST
from check_registered_leaves import check_ranges, ranges
from tls_linked_core import stage, tls_images
from ci_modules import require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicRandomReferenceVectors.lean output")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    address, chunks = tls_images(llvm, args.runner, args.target)
    pc = address("quic_random")
    size = {"x86_64": 263, "arm64": 264, "riscv64": 218}[isa]
    pin = {
        "linux-x86_64": "d871d14f78f1646f37207c919ab57b8e86b6a74cd0bdf11dcd87fd7592b5bc6e",
        "macos-x86_64": "d871d14f78f1646f37207c919ab57b8e86b6a74cd0bdf11dcd87fd7592b5bc6e",
        "windows-x86_64": "22c7f0fc84bba8984dec8755d9a78ff6eaf7a3249f79f36959098f0748770ca2",
        "linux-arm64": "a5b2c42539c071ce0caf035025a30fc95d24a4b58846fc8ad6c309da349151c9",
        "macos-arm64": "a5b2c42539c071ce0caf035025a30fc95d24a4b58846fc8ad6c309da349151c9",
        "windows-arm64": "5d629b0ed77b1e85abd0212662a977786bd9cf66e79397c35dbf2f80b3f8697d",
        "linux-riscv64": "a0dc14bcb636b02243a23345ac2ebebd6af34c5ed18599a9cb45a9a8de51cba4",
    }[args.target]
    entry, _, wrapper = chunks[0]
    data, regions, relocs, _, page = ranges(llvm / "llvm-objdump", args.runner, args.target,
                                            wrapper[:70], entry, symbol="quic_tls_hash")
    offset, = [off + pc - base for base, span, off, flags, _ in regions
               if base <= pc and pc + size <= base + span and flags == "rx"]
    message = data[offset:offset + size]
    require(hashlib.sha256(message).hexdigest() == pin, "wrong random fetch bytes")
    ranges(llvm / "llvm-objdump", args.runner, args.target, message,
           pc, symbol="quic_random")
    copy = address("quic_copy")
    length = {"x86_64": 11, "arm64": 56, "riscv64": 50}[isa]
    offset, = [off + copy - base for base, span, off, flags, _ in regions
               if base <= copy and copy + length <= base + span and flags == "rx"]
    transfer = data[offset:offset + length]
    require(hashlib.sha256(transfer).hexdigest() == IMAGE_DIGEST[isa], "wrong copy bytes")
    if isa == "riscv64":
        message += b"\x13\0"
        transfer += b"\x01\0"
    check_ranges(data, regions, relocs, [(pc, message), (copy, transfer)], page)
    chunks = [(pc, "quic_random", message), (copy, "quic_copy", transfer), chunks[1]]
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "709e0fa380bf2cf5127f48bf906f21210924152423ea7c488628b1acd94c84a0",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_random_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_random with SHA-256 and copy, 1848 vectors at eight alignments")


if __name__ == "__main__":
    main()

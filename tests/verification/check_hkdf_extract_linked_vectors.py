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
import check_hkdf_dependency as dependency
from check_zero_linked import IMAGE_DIGEST as ZERO


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicHkdfExtractReferenceVectors.lean output")
    parser.add_argument("images", type=Path, help="hkdf.dep from check_hkdf_dependency.source")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    address, chunks = tls_images(llvm, args.runner, args.target)
    entry, _, wrapper = chunks[0]
    data, regions, relocs, _, page = ranges(llvm / "llvm-objdump", args.runner, args.target,
                                            wrapper[:70], entry, symbol="quic_tls_hash")
    deps = dependency.check(llvm / "llvm-objdump", args.runner, args.target, dependency.read(args.images, isa))
    chunks = [(pc, symbol, buf) for symbol, (pc, buf) in deps.items()]
    pin = {
        "linux-x86_64": "8ff3d9d08d0020c769d97b26bd4f3cb165f0b37ead11deb01bf91e19077dbcf3",
        "macos-x86_64": "8ff3d9d08d0020c769d97b26bd4f3cb165f0b37ead11deb01bf91e19077dbcf3",
        "windows-x86_64": "e43b837490511a49b2c694cd74f3ba4fa858215ffbeb4af481c3205cddffbf5d",
        "linux-arm64": "d46b5ac95a1a30d0ab88c98052a4d8226c7628e5453ade42f2f7906e745c2d81",
        "macos-arm64": "d46b5ac95a1a30d0ab88c98052a4d8226c7628e5453ade42f2f7906e745c2d81",
        "windows-arm64": "65e3c8a2717991efb023bee3c594aac2389f4af65716fde5764af714311dc13b",
        "linux-riscv64": "ae0f3e547259e87e0c0774a7a256f801c00f21db37c619ebdab0c7d45a2992b2",
    }[args.target]
    for symbol, sizes, expected, pad in (
        ("quic_hkdf_extract", (371, 420, 300), pin, b"\x13\0"),
        ("quic_zero", (11, 48, 34), ZERO[isa], b"\x01\0"),
        ("quic_copy", (11, 56, 50), IMAGE_DIGEST[isa], b"\x01\0"),
    ):
        pc = address(symbol)
        size = sizes[("x86_64", "arm64", "riscv64").index(isa)]
        offset, = [off + pc - base for base, span, off, flags, _ in regions
                   if base <= pc and pc + size <= base + span and flags == "rx"]
        image = data[offset:offset + size]
        fetch = image
        if isa == "riscv64":
            fetch = data[offset:offset + size + len(pad)]
            require(fetch == image + pad, f"wrong {symbol} fetch padding")
        require(hashlib.sha256(image).hexdigest() == expected, f"wrong {symbol} bytes")
        ranges(llvm / "llvm-objdump", args.runner, args.target, image, pc, symbol=symbol)
        chunks.append((pc, symbol, fetch))
    check_ranges(data, regions, relocs, [(at, buf) for at, _, buf in chunks], page)
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "da21fadece36390a8cc3315e06dbb2fe73104cee5b06c183b174f3828af6e4d4",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_hkdf_extract_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_hkdf_extract with zero, copy, HKDF, HMAC and SHA-256, 1280 vectors at 64 alignment pairs and 16 overlapping layouts")


if __name__ == "__main__":
    main()

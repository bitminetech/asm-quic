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
from ci_replay import IMAGES


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicSendVNReferenceVectors.lean output")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    address, chunks = tls_images(llvm, args.runner, args.target)
    entry, _, wrapper = chunks[0]
    data, regions, relocs, _, page = ranges(llvm / "llvm-objdump", args.runner, args.target,
                                            wrapper[:70], entry, symbol="quic_tls_hash")
    pin = {"x86_64": "a513c8ba4d8be2fa9046b560679f6ff7af542acffa1314ae40bf386b39ed8704",
           "arm64": "595202097972b3758a0b549245be4921e93d02a2e5e65142a011bdf0aee5bc01",
           "riscv64": "3c5f3f6e4004b065bf6e7eae9e20c9ee9354e0716afc9114ae65321137a6f3ab"}[isa]
    chunks = [chunks[1]]
    random_pin = IMAGES["Random"][isa]
    if isa != "riscv64":
        random_pin = random_pin[args.target.split("-")[0]]
    for symbol, sizes, expected, pad in (
        ("quic_send_vn", (376, 500, 434), pin, b"\x01\0"),
        ("quic_action", (84, 100, 66), IMAGES["Action"][isa], b"\x01\0"),
        ("quic_copy", (11, 56, 50), IMAGE_DIGEST[isa], b"\x01\0"),
        ("quic_random", (263, 264, 218), random_pin, b"\x13\0"),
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
        checked = fetch if symbol in ("quic_action", "quic_random") else image
        require(hashlib.sha256(checked).hexdigest() == expected, f"wrong {symbol} bytes")
        ranges(llvm / "llvm-objdump", args.runner, args.target, image, pc, symbol=symbol)
        chunks.append((pc, symbol, fetch))
    check_ranges(data, regions, relocs, [(at, buf) for at, _, buf in chunks], page)
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "c50b2c4dadc4e58165f63fbd8deadf71ea45194c4b719fac39875ea634c362b7",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_send_vn_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_send_vn with action, copy, random and SHA-256, 1764 vectors at eight alignments")


if __name__ == "__main__":
    main()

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
from ci_replay import IMAGES
from ci_modules import require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicPeerIDOkReferenceVectors.lean output")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    address, chunks = tls_images(llvm, args.runner, args.target)
    pc = address("quic_peer_id_ok")
    size = {"x86_64": 388, "arm64": 396, "riscv64": 302}[isa]
    pin = {
        "linux-x86_64": "cf704fb08482706858c489808ca1efe05126b414d33494ec69daff20cda0b98e",
        "macos-x86_64": "cf704fb08482706858c489808ca1efe05126b414d33494ec69daff20cda0b98e",
        "windows-x86_64": "206fee5da7f052ccd3d591d04e9c56b11fb28305254b2fdbe6824b323bdb96c3",
        "linux-arm64": "41999c935c875846e8182cdbce02c288e2fe6ea4f534a41ea9da65c8ad108a61",
        "macos-arm64": "41999c935c875846e8182cdbce02c288e2fe6ea4f534a41ea9da65c8ad108a61",
        "windows-arm64": "eea4ae4ab271608526340d5e230881482ba9d3404ac935bf4fc7dbf7ed54bf08",
        "linux-riscv64": "24446615a6ff609314c6801a5db7ff4a9ce53d186fecdc380fca60dbb3d4716b",
    }[args.target]
    entry, _, wrapper = chunks[0]
    data, regions, relocs, _, page = ranges(llvm / "llvm-objdump", args.runner, args.target,
                                            wrapper[:70], entry, symbol="quic_tls_hash")
    offset, = [off + pc - base for base, span, off, flags, _ in regions
               if base <= pc and pc + size <= base + span and flags == "rx"]
    message = data[offset:offset + size]
    require(hashlib.sha256(message).hexdigest() == pin, "wrong peer_id_ok fetch bytes")
    ranges(llvm / "llvm-objdump", args.runner, args.target, message,
           pc, symbol="quic_peer_id_ok")
    copy = address("quic_copy")
    length = {"x86_64": 11, "arm64": 56, "riscv64": 50}[isa]
    offset, = [off + copy - base for base, span, off, flags, _ in regions
               if base <= copy and copy + length <= base + span and flags == "rx"]
    transfer = data[offset:offset + length]
    require(hashlib.sha256(transfer).hexdigest() == IMAGE_DIGEST[isa], "wrong copy bytes")
    if isa == "riscv64":
        message += b"\x01\0"
        transfer += b"\x01\0"
    chunks = [(pc, "quic_peer_id_ok", message), (copy, "quic_copy", transfer), chunks[1]]
    for symbol, key, sizes in (
        ("quic_bytes_is", "BytesIs", {"x86_64": 33, "arm64": 48, "riscv64": 44}),
        ("quic_equal", "Equal", {"x86_64": 68, "arm64": 68, "riscv64": 44}),
    ):
        start, size = address(symbol), sizes[isa]
        offset, = [off + start - base for base, span, off, flags, _ in regions
                   if base <= start and start + size <= base + span and flags == "rx"]
        image = data[offset:offset + size]
        require(hashlib.sha256(image).hexdigest() == IMAGES[key][isa], f"wrong {symbol} bytes")
        if isa == "riscv64" and key == "Equal":
            image += b"\x13\0"
        chunks.append((start, symbol, image))
    check_ranges(data, regions, relocs, [(at, buf) for at, _, buf in chunks], page)
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "84470e3a390adee392058436a3b46e79377fe4ff29fbe4e1e6b0f41e82e462c7",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_peer_id_ok_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_peer_id_ok with SHA-256, copy and comparison, 4128 vectors at two alignments")


if __name__ == "__main__":
    main()

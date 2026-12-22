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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicKeyUpdateReferenceVectors.lean output")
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
        "linux-x86_64": "22835e070e09b4b05c6067bf77dd9c4aae12163ff974a2f6b04c9b0f68baef2c",
        "windows-x86_64": "a19a0f1957880ef28c4136ba07ce8d7045daa08a51f06a147a4ed9b063b4e9fc",
        "macos-x86_64": "22835e070e09b4b05c6067bf77dd9c4aae12163ff974a2f6b04c9b0f68baef2c",
        "linux-arm64": "5147647dfa631882a4090ea304aaefe6aac5614f24c14ffb1214ee6f444e19df",
        "windows-arm64": "13fcd9bb37430c1890d93cee039bf1abe4d296ba90fd37894c8987e8c0994df1",
        "macos-arm64": "5147647dfa631882a4090ea304aaefe6aac5614f24c14ffb1214ee6f444e19df",
        "linux-riscv64": "fdcfe63f53c61b513d50c61e75d3d8ba2e5f118381cb4c58d34e2fe797209c8a"
    }[args.target]
    wrapper_pin = {
        "x86_64": "591461f2cf841a21d676762468b4e6aa989c42e8e3bc3ec5223419f322058fe4",
        "arm64": "e910b892ee8d93f9dc70ff5b8ba581a4e5b8b662cea24a916f266b6c2d3b4fb8",
        "riscv64": "4d2da600967cde9f8932a1b579d32d77ac3dd2d3287c3e2ca6deba42ea899dba"
    }[isa]
    next_rx = {
        "x86_64": "f91613d2d2d211b3121c2c6e1ae23e254015f9104b4141933f56ed1f88153f88",
        "arm64": "b21e28146452e16e98c76489489e831cb5227db2c06a71c193243bc183949a14",
        "riscv64": "ab8dd9b8b321d753bda32735bdd89ddaa7c7cfc9b3f724ce1764183460c76dea",
    }[isa]
    update = {
        "x86_64": "8369cce742c48c77e7de69698b5d9a239d4c621c600b65d984f022ec806a961a",
        "arm64": "6c1aa052d98a88c18275836857f8ece2539ae779ee687eeae98bcf16a30ce582",
        "riscv64": "dc6c9f8372408d9409fcbde1da1429c1b05c8f6b60b92955e0f03545d589779e",
    }[isa]
    for symbol, sizes, expected, pad in (
        ("quic_key_update", (444, 504, 426), update, b"\x13\0"),
        ("quic_next_rx_keys", (125, 140, 134), next_rx, b"\x13\0"),
        ("quic_derive_keys", (147, 164, 142), wrapper_pin, b"\x01\0"),
        ("quic_expand_label", (530, 568, 552), pin, b"\x13\0"),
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
    ku = address("quic_next_rx_keys") + {"x86_64": 18111, "arm64": 17343, "riscv64": 13983}[isa]
    chunks.append((ku, "update_label", b"quic ku"))
    literals = address("quic_derive_keys") + {"x86_64": 4230, "arm64": 4782, "riscv64": 4150}[isa]
    chunks.append((literals, "key_labels", b"quic keyquic ivquic hp"))
    check_ranges(data, regions, relocs, [(at, buf) for at, _, buf in chunks], page)
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "d4b62b831a1f3a05cdb2c9b14b815ed6483bca6af3fce77a9ae988afff21839b",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_key_update_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_key_update with both roles and phases, 1024 vectors at 16 layouts")


if __name__ == "__main__":
    main()

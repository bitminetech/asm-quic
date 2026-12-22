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
    parser.add_argument("reference", type=Path, help="QuicFinMessageReferenceVectors.lean output")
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
    chunks = [chunks[0]] + [(pc, symbol, buf) for symbol, (pc, buf) in deps.items()]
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
        "linux-x86_64": "b8dca0884856557b935be07cefa507c7daeacb3480f375b3b391b8c5f975011e",
        "windows-x86_64": "20af866ec787f37de3956c15eb6d8ad5845f4b413a9d176f966d8972159a78b0",
        "macos-x86_64": "b8dca0884856557b935be07cefa507c7daeacb3480f375b3b391b8c5f975011e",
        "linux-arm64": "a1799ab0922797affc797121adfac2fad7620acfd19aa053c36797beccb526c2",
        "windows-arm64": "ce09f7aa89e8b3885e460f4e4ce17c22b9a8cd09c5b712838196f28765c73e5f",
        "macos-arm64": "a1799ab0922797affc797121adfac2fad7620acfd19aa053c36797beccb526c2",
        "linux-riscv64": "ca0d5f872b3aea2d1f2dbe5d87a08ff86a366a31bf27d578a3d1fe5d574503df"
    }[args.target]
    message_pin = {
        "x86_64": "9d42f062baaf309fb4c8603b3b446dbc2472b2b653c9ffea83994a1c940cc1f2",
        "arm64": "2847ba6b552d0016d86dde41cd191df295e3dfd403a99bb608ee6c916badd07c",
        "riscv64": "bd91cd50634284ada086fae10c4a1e4493a644e437fe33d44660599cee51efc2",
    }[isa]
    for symbol, sizes, expected, pad in (
        ("quic_fin_message", (73, 100, 96), message_pin, b""),
        ("quic_finished_mac", (261, 308, 222), wrapper_pin, b"\x01\0"),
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
    label = address("quic_finished_mac") + {"x86_64": 18807, "arm64": 18087, "riscv64": 14647}[isa]
    chunks.append((label, "finished_label", b"finished"))
    check_ranges(data, regions, relocs, [(at, buf) for at, _, buf in chunks], page)
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "c1cbb6a371731dbae9e0e6c82fad23cfb47df5b4f476c40ddfdccf9f9b3ea919",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_fin_message_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_fin_message with Finished MAC, Expand-Label, TLS hash and HMAC, 426 vectors at 16 layouts")


if __name__ == "__main__":
    main()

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
    parser.add_argument("reference", type=Path, help="QuicOnFinReferenceVectors.lean output")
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
        "x86_64": "7d34d608369bab8e863fc36fce80a49b94effebe77e98b8ea4c9bd2c99c6850a",
        "arm64": "278e156cda4c2cfce6cc778605ef5ce8d7b6c326b8f8c17c457d4cd58eb32599",
        "riscv64": "0e8ae68dc2f38c86bb9aed383a9218bb15cdbdd18fb4f8efd2e7aed543261c0b"
    }[isa]
    equal_pin = {
        "x86_64": "d8891bf6b1e6ea72a1fafca41c8cff700e43779b8707be5541efa61aef5e9857",
        "arm64": "b88f424681fe7f44b755f61dd3588f938df9bb5ac7e88ff8cf2d2c76d35ea19f",
        "riscv64": "647a64c5e9bae005839b394ab23d59972c5e1f5d379777686bfa2be30523791b",
    }[isa]
    for symbol, sizes, expected, pad in (
        ("quic_on_fin", (217, 212, 190), message_pin, b"\x01\0"),
        ("quic_equal", (68, 68, 44), equal_pin, b""),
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
            "847d26d954a524497607df65c4cb785730a57bb6b8d7b3fb672e9e65e1674d54",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_on_fin_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_on_fin with Finished MAC and equality, 426 inputs at 8 alignments and 6 wire variants")


if __name__ == "__main__":
    main()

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
    parser.add_argument("reference", type=Path, help="QuicInitialKeysReferenceVectors.lean output")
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
    initial_pin = {
        "linux-x86_64": "2dbe66122cf9429abc8918dd20e53bb5dd7658858f5a17ad74c78188cb512562",
        "windows-x86_64": "e5f2f409c62b520f5bc1189d74e2a4b55c9222ad00087b7a742ca063504f5018",
        "macos-x86_64": "2dbe66122cf9429abc8918dd20e53bb5dd7658858f5a17ad74c78188cb512562",
        "linux-arm64": "cd7412bac5766f91d6c83447be4ef464cdba321012ab1a3c1de416b035778995",
        "windows-arm64": "aebb1f6e996fe128ea1329467eaa75466017e2eb214165f6f1038e8f7655a2c8",
        "macos-arm64": "cd7412bac5766f91d6c83447be4ef464cdba321012ab1a3c1de416b035778995",
        "linux-riscv64": "8ce6308e6bfe98c0e12ee4dbb8e9a9ec00874037998a9ca5907ceff600a4b2e2"
    }[args.target]
    api_pin = {
        "x86_64": "59d5c6ffd2c6eabd4b65d3b5e2eeb0da65cb04086bd721d9b4d0951a2a6de693",
        "arm64": "e11fb233b71aae2aa20660f933c15abdc9459f0e7a9e10a76f2c58adcbf6d776",
        "riscv64": "63a17e21eb322334d4458d09df910973cf34c8f99dc66a7b8d53a7f31de4e846"
    }[isa]
    for symbol, sizes, expected, pad in (
        ("quic_initial_keys", (65, 96, 84), api_pin, b"\x13\0"),
        ("quic_initial_derive", (429, 460, 344), initial_pin, b""),
        ("quic_derive_keys", (147, 164, 142), wrapper_pin, b"\x01\0"),
        ("quic_expand_label", (530, 568, 552), pin, b"\x13\0"),
        ("quic_copy", (11, 56, 50), IMAGE_DIGEST[isa], b"\x01\0"),
    ):
        linked = "_" + symbol if symbol == "quic_initial_keys" and args.target.startswith("macos-") else symbol
        pc = address(linked)
        size = sizes[("x86_64", "arm64", "riscv64").index(isa)]
        offset, = [off + pc - base for base, span, off, flags, _ in regions
                   if base <= pc and pc + size <= base + span and flags == "rx"]
        image = data[offset:offset + size]
        fetch = image
        if isa == "riscv64":
            fetch = data[offset:offset + size + len(pad)]
            require(fetch == image + pad, f"wrong {symbol} fetch padding")
        require(hashlib.sha256(image).hexdigest() == expected, f"wrong {symbol} bytes")
        ranges(llvm / "llvm-objdump", args.runner, args.target, image, pc, symbol=linked)
        chunks.append((pc, symbol, fetch))
    literals = address("quic_derive_keys") + {"x86_64": 4230, "arm64": 4782, "riscv64": 4150}[isa]
    salt = bytes.fromhex("38762cf7f55934b34d179ae6a4c80cadccbb7f0a")
    chunks.append((literals - 38, "initial_literals", salt + b"client inserver inquic keyquic ivquic hp"))
    check_ranges(data, regions, relocs, [(at, buf) for at, _, buf in chunks], page)
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "3824a8bd4644dbc579abf3210e8717c378a84df18bf39239c2f177941033695c",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_initial_keys_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_initial_keys including invalid lengths, 653 vectors at 8 layouts")


if __name__ == "__main__":
    main()

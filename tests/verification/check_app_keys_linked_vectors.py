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
    parser.add_argument("reference", type=Path, help="QuicAppKeysReferenceVectors.lean output")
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
        "x86_64": "591461f2cf841a21d676762468b4e6aa989c42e8e3bc3ec5223419f322058fe4",
        "arm64": "e910b892ee8d93f9dc70ff5b8ba581a4e5b8b662cea24a916f266b6c2d3b4fb8",
        "riscv64": "4d2da600967cde9f8932a1b579d32d77ac3dd2d3287c3e2ca6deba42ea899dba"
    }[isa]
    next_rx = {
        "x86_64": "f91613d2d2d211b3121c2c6e1ae23e254015f9104b4141933f56ed1f88153f88",
        "arm64": "b21e28146452e16e98c76489489e831cb5227db2c06a71c193243bc183949a14",
        "riscv64": "ab8dd9b8b321d753bda32735bdd89ddaa7c7cfc9b3f724ce1764183460c76dea",
    }[isa]
    install = {
        "x86_64": "d529247bf3999f9ba48480fe8bcce9ac0c6ce92cbcc3db37c518ca168b67c96d",
        "arm64": "4593b025a442935a1ec83f82ad87543a633d50039e8ee54edd1f1c70f33b9890",
        "riscv64": "4f4419c779af8b5ba8a40d6a2df634aceb074da24d8307886dba9022470741f6",
    }[isa]
    secret = {
        "x86_64": "812d8d21a0f7e911685d1c98118e6f7252767d2fbfabc37398011d095d1413cb",
        "arm64": "5434fa40ca4c6e479b06eef31a09f5d085ac9a42115d5b0417f92589bbed2e7b",
        "riscv64": "c843635eba0589ae77672b6a8437e94461b8c0d197b810c3f74f2cdf1cc34fe9"
    }[isa]
    app = {
        "x86_64": "f595a3b68f7692f24d5688a4242848faa5c951c12fdb1e8d160852e326e3d5cc",
        "arm64": "791b6d75dc03218464c903502d841d07d232ee8564dedef7dd67c2882dca8ef3",
        "riscv64": "1aae9ac9a737166c27e4c1e976993a471ae8c847266c43c6d3070b168805c6b5",
    }[isa]
    for symbol, sizes, expected, pad in (
        ("quic_app_keys", (120, 116, 120), app, b""),
        ("quic_install_keys", (103, 120, 120), install, b""),
        ("quic_derive_secret", (91, 112, 96), secret, b"\x65\x71"),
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
    traffic = address("quic_app_keys") + {"x86_64": 18312, "arm64": 17560, "riscv64": 14200}[isa]
    chunks.append((traffic, "traffic_labels", b"c ap traffics ap traffic"))
    ku = address("quic_next_rx_keys") + {"x86_64": 18111, "arm64": 17343, "riscv64": 13983}[isa]
    chunks.append((ku, "update_label", b"quic ku"))
    literals = address("quic_derive_keys") + {"x86_64": 4230, "arm64": 4782, "riscv64": 4150}[isa]
    chunks.append((literals, "key_labels", b"quic keyquic ivquic hp"))
    check_ranges(data, regions, relocs, [(at, buf) for at, _, buf in chunks], page)
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "dca6e003d8854703635ddd510f7b28d776390d856a37b0635adb32d0f47335e0",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_app_keys_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_app_keys with both directions and next receive keys, 426 vectors at 16 layouts")


if __name__ == "__main__":
    main()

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
    parser.add_argument("reference", type=Path, help="QuicHandshakeKeysReferenceVectors.lean output")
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
    extract = {
        "linux-x86_64": "8ff3d9d08d0020c769d97b26bd4f3cb165f0b37ead11deb01bf91e19077dbcf3",
        "macos-x86_64": "8ff3d9d08d0020c769d97b26bd4f3cb165f0b37ead11deb01bf91e19077dbcf3",
        "windows-x86_64": "e43b837490511a49b2c694cd74f3ba4fa858215ffbeb4af481c3205cddffbf5d",
        "linux-arm64": "d46b5ac95a1a30d0ab88c98052a4d8226c7628e5453ade42f2f7906e745c2d81",
        "macos-arm64": "d46b5ac95a1a30d0ab88c98052a4d8226c7628e5453ade42f2f7906e745c2d81",
        "windows-arm64": "65e3c8a2717991efb023bee3c594aac2389f4af65716fde5764af714311dc13b",
        "linux-riscv64": "ae0f3e547259e87e0c0774a7a256f801c00f21db37c619ebdab0c7d45a2992b2",
    }[args.target]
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
    handshake = {
        "x86_64": "d4aadc2c223221bfef924579529e4416c8d41c6d71daea3e1bb21be61f49e6ae",
        "arm64": "af22df7fc9679ab741b87d65e07756295e87c623dffbc4182bb60aa7a217ae5b",
        "riscv64": "8286bb50807692399471e82feb1972aabacb518af8e02c83098f6c214dc99837",
    }[isa]
    for symbol, sizes, expected, pad in (
        ("quic_handshake_keys", (191, 176, 188), handshake, b""),
        ("quic_install_keys", (103, 120, 120), install, b""),
        ("quic_derive_secret", (91, 112, 96), secret, b"\x65\x71"),
        ("quic_hkdf_extract", (371, 420, 300), extract, b"\x13\0"),
        ("quic_zero", (11, 48, 34), ZERO[isa], b"\x01\0"),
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
    salt = address("quic_handshake_keys") + {"x86_64": 18352, "arm64": 17584, "riscv64": 14240}[isa]
    chunks.append((salt, "derived_salt", bytes.fromhex(
        "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba")))
    chunks.append((salt + 32, "empty_hash", hashlib.sha256(b"").digest()))
    chunks.append((salt + 128, "traffic_labels", b"c hs traffics hs traffic"))
    chunks.append((salt + 176, "derived_label", b"derived"))
    literals = address("quic_derive_keys") + {"x86_64": 4230, "arm64": 4782, "riscv64": 4150}[isa]
    chunks.append((literals, "key_labels", b"quic keyquic ivquic hp"))
    check_ranges(data, regions, relocs, [(at, buf) for at, _, buf in chunks], page)
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "a0a6660501db1647603c94f1ab9352e5fee3287bac96d1042a76c9910dffebc9",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_handshake_keys_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_handshake_keys with both directions and master secret, 426 vectors at 16 layouts")


if __name__ == "__main__":
    main()

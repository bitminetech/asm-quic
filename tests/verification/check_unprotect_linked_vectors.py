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
from check_registered_leaves import LABEL, check_ranges, ranges
from tls_linked_core import stage
from ci_modules import require
import check_aes_dependency as dependency


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicUnprotectReferenceVectors.lean output")
    parser.add_argument("images", type=Path, help="aes.dep from check_aes_dependency.source")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    objdump = llvm / "llvm-objdump"
    deps = dependency.check(objdump, args.runner, args.target, dependency.read(args.images, isa))
    chunks = [(pc, symbol, buf) for symbol, (pc, buf) in deps.items()]
    distance, pin = {
        "linux-x86_64": (75504, "6445a06df33c092249bbba0f4e8c5ca4ed6c66c2ec2a3ff2a7bdff4fca010b80"),
        "windows-x86_64": (-42288, "08d4d88725b5996d97461e75be2e31a6fda793cbc36369cd26c0528c07dd5ab9"),
        "macos-x86_64": (75504, "6445a06df33c092249bbba0f4e8c5ca4ed6c66c2ec2a3ff2a7bdff4fca010b80"),
        "linux-arm64": (74128, "a76d5869bc05f8de0f5e7e4b517667c23c2b57474a0d1c2ff6ea5924782731c0"),
        "windows-arm64": (-34224, "178be2b229af2f1d493e0b8eeae70cbbbac98fd1d8fe002e67eb02e0844aa9f0"),
        "macos-arm64": (74128, "a76d5869bc05f8de0f5e7e4b517667c23c2b57474a0d1c2ff6ea5924782731c0"),
        "linux-riscv64": (63696, "e80ff9d3f9faba52ea3125d6144ceb61b97e9538cedacb36a7d8eb7d7728636e"),
    }[args.target]
    entry = deps["crypto_aes128_ctr"][0] - distance
    size = {"x86_64": 153, "arm64": 156, "riscv64": 120}[isa]
    symbol = "quic_hp_mask"
    labels = [int(m[1], 16) for line in subprocess.check_output([objdump, "-d", args.runner], text=True).splitlines()
              if (m := LABEL.fullmatch(line)) and m[2] == symbol]
    require(labels == [entry], f"missing, ambiguous or displaced {symbol} in {args.target}")
    data, regions, relocs, _, page = ranges(objdump, args.runner, args.target,
                                            deps["crypto_aes128_ctr"][1][:{"arm64": 168, "riscv64": 188, "x86_64": 129}[isa]], entry + distance,
                                            symbol=("_" if args.target.startswith("macos") else "") + "crypto_aes128_ctr")
    offset, = [off + entry - base for base, span, off, flags, _ in regions
               if base <= entry and entry + size <= base + span and flags == "rx"]
    image = data[offset:offset + size]
    require(hashlib.sha256(image).hexdigest() == pin, f"wrong {symbol} bytes")
    ranges(objdump, args.runner, args.target, image, entry, symbol=symbol)
    chunks.append((entry, symbol, image + (b"\x13\0" if isa == "riscv64" else b"")))
    symbols = {
        "x86_64": {
            "quic_mask_header": (-704, 55, "1346eae901dfb5d5d86da7760f313ff30f9c9fa8c6eb68e428297d6244650f05"),
            "quic_copy": (-4544, 11, "5d85582a07accaafef7186daf664e956e188a90757f417ac8765f4ddad05b9f8"),
            "quic_unprotect": (0, 298, "d239c58306906f0de1704b937cbc180528ba8c6aac6939fd94533ea4623c9b01"),
        },
        "arm64": {
            "quic_mask_header": (-848, 68, "094d7a7afe6c6bd3e7d11e24ae35e36d8662a110968fd0e6797c932c7a4f1b67"),
            "quic_copy": (-5072, 56, "bc3356b00497c467bc2c25407f0fa4fadfb3a5e315f17004070c322ebbaaddaa"),
            "quic_unprotect": (0, 356, "306c92dbf9d05450c0b21a31ddf1153752ea01e794562cb0bf917c137b027a3a"),
        },
        "riscv64": {
            "quic_mask_header": (-768, 56, "b737a644aa0d07900dd7e493dfb8b7cb6e0a31b99a99b0c17fb7334aa1e21b0c"),
            "quic_copy": (-4464, 50, "911bde99bca40b592b7507f9edb84dc908265e04d6e2e19db097eb06caa46933"),
            "quic_unprotect": (0, 360, "bf59702161a9c66eb0d7b1db0d35414acb62c27e292198444ca8a5efaa0656ae"),
        },
    }[isa]
    wrapper = entry + {"x86_64": 1056, "arm64": 1184, "riscv64": 1088}[isa]
    lines = subprocess.check_output([objdump, "-d", args.runner], text=True).splitlines()
    for name, (delta, width, sha) in symbols.items():
        pc = wrapper + delta
        labels = [int(m[1], 16) for line in lines if (m := LABEL.fullmatch(line)) and m[2] == name]
        require(labels == [pc], f"missing, ambiguous or displaced {name}")
        off, = [o + pc - b for b, n, o, flags, _ in regions if b <= pc and pc + width <= b+n and flags == "rx"]
        code = data[off:off+width]
        require(hashlib.sha256(code).hexdigest() == sha, f"wrong {name} image")
        ranges(objdump, args.runner, args.target, code, pc, symbol=name)
        if isa == "riscv64":
            code += b"\x01\0" if name == "quic_copy" else b"\x13\0"
        chunks.append((pc, name, code))
    check_ranges(data, regions, relocs, [(at, buf) for at, _, buf in chunks], page)
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "3b6a1b656a33aaa92d6bf2fa6390df908b25de443c13e80deef5fefdc0cd6b05",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_unprotect_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_unprotect 660 vectors at 8 layouts")


if __name__ == "__main__":
    main()

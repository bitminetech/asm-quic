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
    parser.add_argument("reference", type=Path, help="QuicHpMaskReferenceVectors.lean output")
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
    check_ranges(data, regions, relocs, [(at, buf) for at, _, buf in chunks], page)
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "6dd75ddad1ce385c771300f2d8021b9578de21b5d33a62813192856b6be4f1a2",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, chunks)
        subprocess.run(["sh", HERE / "check_hp_mask_linux.sh", isa, path, llvm,
                        args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_hp_mask 131 vectors at 16 layouts")


if __name__ == "__main__":
    main()

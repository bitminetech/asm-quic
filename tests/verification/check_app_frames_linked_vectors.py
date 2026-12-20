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
from tp_linked_core import extract, stage
from ci_modules import require
from ci_replay import image_digest


IMAGES = {
    "x86_64": "209354525e753634c1480f09c0b454b6ab0fd0dacfd7e7f2ac48db3f7166dd22",
    "arm64": "f04671f145de044ad80bd7c6bb2507a1f0fdf79c2ba48f289c7d792758168b62",
    "riscv64": "4c98a85a345218f44bfca3c669d923c72c6eaadcf5072527a5574b3ba017eee4",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicAppFramesReferenceVectors.lean output")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    payload, delta, image = extract(llvm / "llvm-objdump", args.runner.resolve(), args.target,
                                    "quic_stream_at", "quic_app_frames", "quic_layout")
    # The compressed RISC-V return fetch includes the following halfword.
    size = len(image) + (2 if isa == "riscv64" else 0)
    fetched = payload[delta:delta + size]
    require(fetched.startswith(image) and len(fetched) == size and
            hashlib.sha256(fetched).hexdigest() == IMAGES[isa],
            "application frame fetch image changed")
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "992f64038b091b57b39db6515ddde983e32d7bec433d517f23e16ce13c03b37f",
            "expected the generated Lean records")
    # The producer and the loss dispatcher must share the same text image.
    other, lost, handler = extract(llvm / "llvm-objdump", args.runner.resolve(), args.target,
                                   "quic_stream_at", "quic_ref_lost", "quic_layout")
    require(other == payload and lost < delta and
            hashlib.sha256(handler).hexdigest() == image_digest("RefLost", isa, args.target.split("-")[0]),
            "loss dispatcher or linked extent changed")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, "quic_app_frames", payload, delta)
        with (path / "core.s").open("a") as asm:
            asm.write(f'.globl quic_ref_lost\n.set quic_ref_lost, quic_app_frames - {delta - lost}\n')
        subprocess.run(["sh", HERE / "check_app_frames_linux.sh", isa, path, llvm,
                        "--linked-core", args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_app_frames, {len(fetched)} fetch bytes, SHA-256 {hashlib.sha256(fetched).hexdigest()}")


if __name__ == "__main__":
    main()

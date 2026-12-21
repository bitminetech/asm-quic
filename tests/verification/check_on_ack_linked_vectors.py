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
IMAGES = {
    "x86_64": "6398bb1674b112cfb1e60e0adcd2dcf36b881e21e3d8fe387f5caea18067a547",
    "arm64": "5bc5c781e06d0f1c71e5f1a948007cea4beb2d42be16f9121e07bbd2049fb651",
    "riscv64": "30280d5846d1103623b36f544d9429c7e4e064b425a0b086c26bd21fae50f02b"
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicOnAckReferenceVectors.lean output")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    payload, delta, image = extract(llvm / "llvm-objdump", args.runner.resolve(), args.target,
                                    "quic_copy", "quic_on_ack", "quic_conn_deadline")
    size = len(image)
    fetched = payload[delta:delta + size]
    require(fetched.startswith(image) and len(fetched) == size and
            hashlib.sha256(fetched).hexdigest() == IMAGES[isa],
            "ACK handler fetch image changed")
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "2561bc6e045a88fbe6f3c0439bdb21e4990c62db5279512246519c76f05fdaca",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, "quic_on_ack", payload, delta)
        subprocess.run(["sh", HERE / "check_on_ack_linux.sh", isa, path, llvm,
                        "--linked-core", args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_on_ack, {len(fetched)} fetch bytes, SHA-256 {hashlib.sha256(fetched).hexdigest()}")


if __name__ == "__main__":
    main()

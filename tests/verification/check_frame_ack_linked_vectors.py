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



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicFrameAckReferenceVectors.lean output")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    payload, delta, image = extract(llvm / "llvm-objdump", args.runner.resolve(), args.target,
                                    "quic_copy", "quic_frame_ack", "quic_conn_deadline")
    size = len(image)
    fetched = payload[delta:delta + size]
    require(fetched.startswith(image) and len(fetched) == size and
            hashlib.sha256(fetched).hexdigest() == {"x86_64":"73d132e53171376307d1e135a0c554a900d5af9a3b2958bd5605a764022d2ea9","arm64":"315e860b9758d286ad2f2bc229f973e1929bc65ba68062adadf8689218619762","riscv64":"0897775437e347fa7e5feb8469373d9f827d78516e09d10e26c08655ce4d74eb"}[isa],
            "ACK parser fetch image changed")
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "3b99444cf6e506adf5c71f61b3ecd63d41f3d1a1cbf453b6fd8effbd11b63b6c",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, "quic_frame_ack", payload, delta)
        subprocess.run(["sh", HERE / "check_frame_ack_linux.sh", isa, path, llvm,
                        "--linked-core", args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_frame_ack, {len(fetched)} fetch bytes, SHA-256 {hashlib.sha256(fetched).hexdigest()}")


if __name__ == "__main__":
    main()

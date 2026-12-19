"""Run the Lean records against one linked core text slice on Linux.

Use only with trusted runners. This tests the portable core ABI, including
the nested calls. Native loader and caller checks belong to ci_replay.
"""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from tp_linked_core import extract, stage
from ci_modules import require
from ci_replay import image_digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicTPWriteReferenceVectors.lean output")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    payload, delta, image = extract(llvm / "llvm-objdump", args.runner.resolve(), args.target,
                                    "quic_vlen", "quic_tp_write", "quic_cid_is")
    require(hashlib.sha256(image).hexdigest() == image_digest("TPWrite", isa, args.target.split("-")[0]),
            "writer bytes differ from the registered image")
    require(args.reference.read_text().startswith("#define QUIC_TP_WRITE_LEAN 1\n"),
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, "quic_tp_write", payload, delta)
        subprocess.run(["sh", HERE / "check_tp_write_linux.sh", isa, path, llvm,
                        "--linked-core", args.qemu], check=True, cwd=path,
                       env=dict(os.environ, TP_WRITE_REFERENCE=str(args.reference.resolve())))
    print(f"PASS {args.target} quic_tp_write, 440 Lean records")


if __name__ == "__main__":
    main()

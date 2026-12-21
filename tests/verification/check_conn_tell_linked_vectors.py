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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicConnTellReferenceVectors.lean output")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    payload, delta, image = extract(llvm / "llvm-objdump", args.runner.resolve(), args.target,
                                    "quic_copy", "quic_conn_tell", "quic_conn_deadline")
    size = len(image)
    fetched = payload[delta:delta + size]
    require(fetched.startswith(image) and len(fetched) == size and
            hashlib.sha256(fetched).hexdigest() == image_digest("ConnTell", isa, args.target.split("-")[0]),
            "connection notifier fetch image changed")
    require(hashlib.sha256(args.reference.read_bytes()).hexdigest() ==
            "56cf907eef198aa44a5811980231124db76dff39ff38928f10b30881dad3acfb",
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, "quic_conn_tell", payload, delta)
        subprocess.run(["sh", HERE / "check_conn_tell_linux.sh", isa, path, llvm,
                        "--linked-core", args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_conn_tell, {len(fetched)} fetch bytes, SHA-256 {hashlib.sha256(fetched).hexdigest()}")


if __name__ == "__main__":
    main()

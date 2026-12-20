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

FETCH = {
    "x86_64": "364cc06adb820746b5db3e606f455e52b958c8d3799abad2dbcf0817e00c1c6c",
    "arm64": "c173d2f895ab6f5525fcbf6c3ae56fcffd86e039b8800633b5c09300844dbee6",
    "riscv64": "3e65ce44a369688d870449b40d8f3a123df348830ced21c152eea3e1722fb877",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("runner", type=Path)
    parser.add_argument("llvm", type=Path)
    parser.add_argument("reference", type=Path, help="QuicStreamOutReferenceVectors.lean output")
    parser.add_argument("--qemu", default="")
    args = parser.parse_args()
    isa = args.target.split("-")[1]
    llvm = args.llvm.resolve()
    payload, delta, image = extract(llvm / "llvm-objdump", args.runner.resolve(), args.target,
                                    "quic_stream_index", "quic_stream_out", "quic_layout")
    # The compressed RISC-V return fetch includes the following halfword.
    size = len(image) + (2 if isa == "riscv64" and len(image) % 4 == 2 else 0)
    fetched = payload[delta:delta + size]
    require(fetched.startswith(image) and len(fetched) == size and
            hashlib.sha256(fetched).hexdigest() == FETCH[isa],
            "stream output fetch image changed")
    require(args.reference.read_text().startswith("static const struct vector cases[] = {\n"),
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        stage(path, "quic_stream_out", payload, delta)
        subprocess.run(["sh", HERE / "check_stream_out_linux.sh", isa, path, llvm,
                        "--linked-core", args.reference.resolve(), args.qemu], check=True, cwd=path)
    print(f"PASS {args.target} quic_stream_out, {len(fetched)} fetch bytes, SHA-256 {hashlib.sha256(fetched).hexdigest()}")


if __name__ == "__main__":
    main()

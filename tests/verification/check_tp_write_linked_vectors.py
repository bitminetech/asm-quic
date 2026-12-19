"""Run the Lean records against one linked core text slice on Linux.

Use only with trusted runners. This tests the portable core ABI, including
the nested calls. Native loader and caller checks belong to ci_replay.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_registered_leaves import INSTRUCTION, instruction_bytes, ranges
from check_put16_linked import check_ranges
from ci_modules import require
from ci_replay import image_digest


def extract(objdump, artifact, target):
    system, isa = target.split("-")
    text = subprocess.check_output([objdump, "-d", artifact], text=True)

    def address(symbol):
        matches = re.findall(rf"^([0-9a-f]+) <{symbol}>:", text, re.M)
        require(len(matches) == 1, f"expected a unique {symbol} entry")
        return int(matches[0], 16)

    start, entry, end = map(address, ("quic_vlen", "quic_tp_write", "quic_cid_is"))
    require(start < entry < end, "unexpected text order")
    image = bytearray()
    for line in text.splitlines():
        m = INSTRUCTION.fullmatch(line)
        if m and entry <= int(m[1], 16) < end:
            require(int(m[1], 16) == entry + len(image), "instruction gap")
            image.extend(instruction_bytes(m[2].strip(), isa))
            if m[3].strip().startswith("ret"):
                break
    require(hashlib.sha256(image).hexdigest() == image_digest("TPWrite", isa, system),
            "writer bytes differ from the registered image")
    data, regions, relocs, _, page = ranges(objdump, artifact, target, bytes(image), entry,
                                            symbol="quic_tp_write")
    offset, = [off + start - base for base, size, off, flags, _ in regions
               if base <= start and end <= base + size and flags == "rx"]
    payload = data[offset:offset + end - start]
    check_ranges(data, regions, relocs, [(start, payload)], page)
    return payload, entry - start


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
    payload, delta = extract(llvm / "llvm-objdump", args.runner.resolve(), args.target)
    require(args.reference.read_text().startswith("#define QUIC_TP_WRITE_LEAN 1\n"),
            "expected the generated Lean records")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        (path / "core.bin").write_bytes(payload)
        (path / "core.s").write_text(
            f'.text\n.balign 16\n.incbin "core.bin",0,{delta}\n'
            f'.globl quic_tp_write\nquic_tp_write:\n.incbin "core.bin",{delta}\n')
        subprocess.run(["sh", HERE / "check_tp_write_linux.sh", isa, path, llvm,
                        "--linked-core", args.qemu], check=True, cwd=path,
                       env=dict(os.environ, TP_WRITE_REFERENCE=str(args.reference.resolve())))
    print(f"PASS {args.target} quic_tp_write, 440 Lean records")


if __name__ == "__main__":
    main()

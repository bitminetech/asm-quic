"""Development-only binding of the admission fragments. Produces no proof ticks.

Run with the independently built caller modules on LEAN_PATH, the pinned Lean
bin directory and the seven linked runners used by the ring-free checks.
"""
from pathlib import Path
import ast
import hashlib
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from ci_modules import BINARIES, digest, require
from check_may_elicit_linked import (GATE, RING, SEALED_IMAGES, check, disassemble, image_at)
from check_elicit_baseline import PROFILE

# Full caller hash covers even the intervals whose Lean proofs are still open.
IMAGES = {
    "arm64": (152, 28, "159409b1e7cd421c85e0d62b32b407c5d63600540414a88202b31743dc5ddb65"),
    "riscv64": (136, 22, "1c41c68ff539b6ac8f11f22e2104763bb3cc024ad0c33f9055986461620fa4dc"),
    "x86_64": (162, 26, "a1b2beb6e23499d8e620a48a9cefc9327aa79cb86f956e74b10d5ae9040a08d8"),
}


def extract(lean, isa, targets):
    if isa == "arm64":
        modules = ["ARM64Frame"]
        fragment = "ARM64Frame.words.map BitVec.toNat"
    elif isa == "x86_64":
        modules = ["X86Frame", "X86Middle", "X86Exit"]
        fragment = ("(X86Frame.prefixBytes ++ X86Frame.middleBytes ++ X86Frame.exitBytes)"
                    ".map UInt8.toNat")
    else:
        modules = ["RVCall", "RVFetch"]
        fragment = "(RVImage.bytes.map BitVec.toNat, RVCall.encoded.toNat)"
    source = "import Expected.QuicMayElicitLinked\n"
    source += "".join(f"import Expected.QuicMayElicit{m}\n" for m in modules)
    source += "open Quic.MayElicit\n"
    for target in targets:
        coord = f"(coordinates .{PROFILE[target]})"
        source += (f'#eval IO.FS.writeFile "{target}" (reprStr ({coord}.gate.toNat, '
                   f'{coord}.ring.toNat, {coord}.call.toNat))\n')
    source += f'#eval IO.FS.writeFile "fragment" (reprStr ({fragment}))\n'
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        (path / "Extract.lean").write_text(source)
        subprocess.run([lean, "Extract.lean"], cwd=path, check=True)
        coordinates = {t: ast.literal_eval((path / t).read_text()) for t in targets}
        return coordinates, ast.literal_eval((path / "fragment").read_text())


def main(isa, root, objdump, lean):
    require(digest(lean) == BINARIES["lean"] and digest(objdump) == BINARIES["llvm-objdump"],
            "unexpected tool digest")
    targets = [t for t in PROFILE if t.endswith("-" + isa)]
    coordinates, fragment = extract(lean, isa, targets)
    size, ring_size, sha = IMAGES[isa]
    for t in targets:
        runner = root / t / ("runner.exe" if t.startswith("windows") else "runner")
        symbols, instructions, _ = disassemble(objdump, runner, isa)
        start, callee, call = coordinates[t]
        require((symbols[GATE], symbols[RING]) == (start, callee), "incorrect entry coordinates")
        gate = image_at(instructions, start, size)
        ring = image_at(instructions, callee, ring_size)
        require(hashlib.sha256(ring).hexdigest() == SEALED_IMAGES[isa][1], "callee image changed")
        result = check(objdump, runner, t, gate, ring)
        require(result["body_sha256"] == sha and result["ring_call"]["site"] == hex(call),
                "caller body or call changed")
        if isa == "x86_64":
            require(gate == bytes(fragment), "wrong x86-64 instruction bytes")
        elif isa == "arm64":
            require(gate == b"".join(w.to_bytes(4, "little") for w in fragment), "wrong ARM64 words")
        else:
            require(gate == bytes(fragment[0]), "wrong RV64 instruction bytes")
            require(instructions[call] == fragment[1].to_bytes(4, "little"), "wrong RV64 call")
        print(f"PASS fragments {t} {len(result['incoming'])} callers {digest(runner)}")


if __name__ == "__main__":
    main(sys.argv[1], *(Path(arg).resolve() for arg in sys.argv[2:]))

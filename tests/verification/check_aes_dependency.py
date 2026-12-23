"""Compare the seven linked AES routines and literal pool with Lean."""
import ast
import hashlib
import subprocess

from check_registered_leaves import LABEL, check_ranges, ranges
from ci_modules import require


SYMBOLS = tuple("crypto_aes128_" + part for part in
                ("ctr", "expand", "ctr_xor", "encrypt4", "bitslice", "sbox", "mix"))
POOL = "aes_literals"
PINS = {
    "arm64": "076ddeb81f1ab3ebf776ede9848836ff95cc92af4da3ddc00c1ac8712d960f80",
    "riscv64": "4f676e34fbf2973167b7879b20ec8db7247bf741e75a145fce81c6e4751a6880",
    "x86_64": "f4201fba4dee9fc354293dea879464060c18a3c98347c7f965a655f1f0a5bfc9",
}


def source(isa):
    arch = {"arm64": "ARM64", "x86_64": "X86_64", "riscv64": "RISCV64"}[isa]
    return f"""import Models.AsmCrypto.AES128CTRImage
open Crypto.AES128CTR.{arch}

def dependency : List (Nat × Array UInt8) :=
  [(ctrOffset, ctrInstructions.foldl (· ++ ·) #[]),
   (expandOffset, expandInstructions.foldl (· ++ ·) #[]),
   (ctrXorOffset, ctrXorInstructions.foldl (· ++ ·) #[]),
   (encrypt4Offset, encrypt4Instructions.foldl (· ++ ·) #[]),
   (bitsliceOffset, bitsliceInstructions.foldl (· ++ ·) #[]),
   (sboxOffset, sboxInstructions.foldl (· ++ ·) #[]),
   (mixOffset, mixInstructions.foldl (· ++ ·) #[]),
   (literalsOffset, literals)]

#eval IO.FS.writeFile "aes.dep" (reprStr (dependency.map fun (off,b) => (off,b.toList.map UInt8.toNat)))
"""


def extract(job, isa):
    src = job.out / "AESDependency.lean"
    src.write_text(source(isa))
    job.run("lean", src)
    return read(job.out / "aes.dep", isa)


def read(file, isa):
    rows = ast.literal_eval(file.read_text())
    table = {s: (off, bytes(b)) for s, (off, b) in zip((*SYMBOLS, POOL), rows, strict=True)}
    digest = hashlib.sha256()
    for off, data in table.values():
        digest.update(off.to_bytes(8, "little"))
        digest.update(len(data).to_bytes(8, "little"))
        digest.update(data)
    require(digest.hexdigest() == PINS[isa], f"unreviewed AES image or offset for {isa}")
    return table


def check(objdump, path, target, table):
    system, isa = target.split("-")
    entry = ("_" if system == "macos" else "") + SYMBOLS[0]
    labels = {name: [] for name in (entry, *SYMBOLS[1:])}
    for line in subprocess.check_output([objdump, "-d", path], text=True).splitlines():
        if (m := LABEL.fullmatch(line)) and m[2] in labels:
            labels[m[2]].append(int(m[1], 16))
    require(all(len(v) == 1 for v in labels.values()), f"missing or ambiguous AES dependency in {target}")
    base = labels[entry][0]
    protected = {}
    for name, (off, image) in table.items():
        pc = base + off
        if name != POOL:
            symbol = entry if name == SYMBOLS[0] else name
            require(labels[symbol] == [pc], f"misplaced {name} in {target}")
            data, regions, relocs, _, page = ranges(objdump, path, target, image, pc, symbol=symbol)
            # Bind the extra halfword at the end of each RISC-V fetch window.
            # The bitslice routine already ends at the start of sbox.
            if isa == "riscv64" and name != "crypto_aes128_bitslice":
                image += b"\x01\0" if name == "crypto_aes128_expand" else b"\x13\0"
        protected[name] = (pc, image)
    check_ranges(data, regions, relocs, list(protected.values()), page)
    return protected

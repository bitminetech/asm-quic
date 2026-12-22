"""Check SHA-256, HMAC and HKDF bytes, relative placements and loader mappings."""
import ast
import hashlib
import subprocess

from check_registered_leaves import LABEL, check_ranges, ranges
from ci_modules import require


SYMBOLS = ("crypto_sha256", "crypto_hmac_sha256", "crypto_hmac_key", "crypto_hmac_finish",
           "crypto_hkdf_extract", "crypto_hkdf_expand")
PINS = {
    "arm64": "79e92e5689923c452a4f52a064cba5e97aa69ca506a4b7874dad3d3134890a85",
    "riscv64": "5b88ad60628cd2905b3ec95a442a91dba01a88713f4f679201ab28efa16cab94",
    "x86_64": "c2b10b749aedf9a5b66eb40a17986358119f11fa5339aaea7359dfcce6a22433",
}


def source(isa):
    arch = {"arm64": "ARM64", "x86_64": "X86_64", "riscv64": "RISCV64"}[isa]
    sha = {"arm64": "(Crypto.ARM64.Imported.program 0).code.map UInt8.ofBitVec |>.toArray",
           "x86_64": "Crypto.X86_64.image", "riscv64": "Crypto.RISCV64.image"}[isa]
    imports = {"arm64": "ARM64", "x86_64": "X86SHA256Image", "riscv64": "RISCV64SHA256Image"}[isa]
    return f"""import Models.AsmCrypto.HKDFSHA256Image
import Models.AsmCrypto.{imports}
open Crypto.HMACSHA256.{arch} Crypto.HKDFSHA256.{arch}
def dependency : List (Int × Array UInt8) :=
  (sha256Offset, {sha}) :: [entry,key,finish,extract,expand].map fun r => (r.offset,r.image)
#eval IO.FS.writeFile "hkdf.dep" (reprStr (dependency.map fun (off,b) => (off,b.toList.map UInt8.toNat)))
"""


def extract(job, isa):
    src = job.out / "HKDFDependency.lean"
    src.write_text(source(isa))
    job.run("lean", src)
    return read(job.out / "hkdf.dep", isa)


def read(file, isa):
    rows = ast.literal_eval(file.read_text())
    table = {s: (off, bytes(b)) for s, (off, b) in zip(SYMBOLS, rows, strict=True)}
    digest = hashlib.sha256()
    for off, data in table.values():
        digest.update(off.to_bytes(8, "little", signed=True))
        digest.update(len(data).to_bytes(8, "little"))
        digest.update(data)
    require(digest.hexdigest() == PINS[isa], f"unreviewed HKDF image or offset for {isa}")
    return table


def check(objdump, path, target, table):
    system, isa = target.split("-")

    def linked(name):
        return "_" + name if system == "macos" and name not in SYMBOLS[2:4] else name

    labels = {linked(name): [] for name in SYMBOLS}
    for line in subprocess.check_output([objdump, "-d", path], text=True).splitlines():
        if (m := LABEL.fullmatch(line)) and m[2] in labels:
            labels[m[2]].append(int(m[1], 16))
    require(all(len(v) == 1 for v in labels.values()), f"missing or ambiguous HKDF dependency in {target}")
    base = labels[linked("crypto_hmac_sha256")][0]
    protected = []
    for name in SYMBOLS:
        off, image = table[name]
        entry = base + off
        require(labels[linked(name)] == [entry], f"misplaced {name} in {target}")
        size = len(image)
        if name == "crypto_sha256":
            size = {"arm64": 604, "x86_64": 0x385, "riscv64": 0x416}[isa]
        data, regions, relocations, _, page = ranges(objdump, path, target, image[:size], entry,
                                                     symbol=linked(name))
        protected.append((entry, image))
    check_ranges(data, regions, relocations, protected, page)
    return dict(zip(SYMBOLS, protected, strict=True))

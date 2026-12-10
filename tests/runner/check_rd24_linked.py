"""Compare the seven development runners against externally pinned reader images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from check_put16_arm64_image import check as check_elf
from check_put16_arm64_pe import check_image as check_pe

FORMATS = {
    "linux-x86_64": "elf64-x86-64",
    "linux-arm64": "elf64-littleaarch64",
    "linux-riscv64": "elf64-littleriscv",
    "macos-x86_64": "mach-o 64-bit x86-64",
    "macos-arm64": "mach-o arm64",
    "windows-x86_64": "coff-x86-64",
    "windows-arm64": "coff-arm64",
}
PE_MACHINES = {"x86_64": 0x8664, "arm64": 0xAA64}
ELF_MACHINES = {"x86_64": 62, "arm64": 183, "riscv64": 243}
IMAGE_SIZES = {"x86_64": 39, "arm64": 56, "riscv64": 38}
INSTRUCTION = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f ]+)\t(.+)$", re.MULTILINE)
READERS = {
    "quic_rd24": (IMAGE_SIZES, {"quic_on_cert": 2}),
    "quic_rd16": ({"x86_64": 30, "arm64": 44, "riscv64": 30}, {
        "quic_on_server_hello": 9, "quic_on_ee": 3, "quic_alpn_libp2p": 1,
        "quic_sigalgs_ok": 2, "quic_on_cr": 3, "quic_on_cert": 1,
        "quic_on_cv": 2, "quic_on_client_hello": 12,
    }),
    "quic_rd8": ({"x86_64": 21, "arm64": 36, "riscv64": 22}, {
        "quic_on_server_hello": 2, "quic_alpn_libp2p": 1, "quic_on_cr": 1,
        "quic_on_cert": 1, "quic_on_client_hello": 4,
    }),
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def run_disassembler(objdump, artifact, symbol, file_format):
    text = subprocess.check_output(
        [objdump, "-d", f"--disassemble-symbols={symbol}", artifact], text=True
    )
    if f"file format {file_format}\n" not in text:
        raise ValueError(f"unexpected linked format in {artifact}")
    entries = re.findall(rf"^([0-9a-f]+) <{symbol}>:$", text, re.MULTILINE)
    if len(entries) != 1:
        raise ValueError(f"expected one linked symbol {symbol} in {artifact}")
    return int(entries[0], 16), INSTRUCTION.findall(text)


def encoded_bytes(raw, isa):
    if isa == "x86_64":
        return bytes.fromhex(raw)
    word = raw.strip()
    return int(word, 16).to_bytes(len(word) // 2, byteorder="little")


def signed(value, width):
    sign = 1 << (width - 1)
    return (value ^ sign) - sign


def direct_target(isa, address, code):
    if isa == "x86_64" and len(code) == 5 and code[0] == 0xE8:
        return address + 5 + int.from_bytes(code[1:], "little", signed=True)
    word = int.from_bytes(code, "little")
    if isa == "arm64" and len(code) == 4 and word >> 26 == 0x25:
        return address + 4 * signed(word & 0x3FFFFFF, 26)
    if isa == "riscv64" and len(code) == 4 and word & 0xFFF == 0xEF:
        immediate = (
            ((word >> 31) << 20)
            | (((word >> 12) & 0xFF) << 12)
            | (((word >> 20) & 1) << 11)
            | (((word >> 21) & 0x3FF) << 1)
        )
        return address + signed(immediate, 21)
    raise ValueError("TLS parser has an unexpected calling instruction")


def check_macho(objdump, artifact, data, entry, expected):
    headers = subprocess.check_output([objdump, "--macho", "--private-headers", artifact], text=True)
    if "LC_DYLD_CHAINED_FIXUPS" in headers:
        raise ValueError("unsupported chained fixups in the macOS development runner")
    text_segments = [
        command for command in re.split(r"^Load command [0-9]+\s*$", headers, flags=re.MULTILINE)
        if re.search(r"^\s*cmd LC_SEGMENT_64\s*$", command, re.MULTILINE)
        and re.search(r"^\s*segname __TEXT\s*$", command, re.MULTILINE)
    ]
    if len(text_segments) != 1:
        raise ValueError("expected one Mach-O __TEXT segment")
    segment, *sections = re.split(r"^Section\s*$", text_segments[0], flags=re.MULTILINE)
    if not re.search(r"^\s*initprot r-x\s*$", segment, re.MULTILINE):
        raise ValueError("Mach-O __TEXT is not a read-only executable segment")
    text = [section for section in sections if re.search(r"^\s*sectname __text\s*$", section, re.MULTILINE)]
    if len(text) != 1:
        raise ValueError("expected one Mach-O __text section")

    def field(record, name):
        match = re.search(rf"^\s*{name} (0x[0-9a-fA-F]+|[0-9]+)\s*$", record, re.MULTILINE)
        if not match:
            raise ValueError(f"missing Mach-O {name} field")
        return int(match.group(1), 0)

    virtual, file_offset, length = (field(segment, name) for name in ("vmaddr", "fileoff", "filesize"))
    address, offset, size, relocations = (field(text[0], name) for name in ("addr", "offset", "size", "nreloc"))
    mapped = file_offset + entry - virtual
    if (entry < max(address, virtual) or entry + len(expected) > min(address + size, virtual + length)
            or mapped != offset + entry - address or relocations or data[mapped:mapped + len(expected)] != expected):
        raise ValueError("Mach-O reader is outside the expected file-backed executable span")
    fixups = subprocess.check_output(
        [objdump, "--macho", "--rebase", "--bind", "--lazy-bind", "--weak-bind", artifact], text=True
    )
    for match in re.finditer(r"^__\S+\s+__\S+\s+(0x[0-9a-fA-F]+)\s+", fixups, re.MULTILINE):
        target = int(match.group(1), 16)
        if target < entry + len(expected) and target + 8 > entry:
            raise ValueError("Mach-O loader fixup overlaps the reader image")


def check_profile(root, artifact_record, profile, images, objdump, symbol, sizes, callers):
    os, isa = profile.split("-", 1)
    artifact = root / artifact_record["path"]
    artifact_bytes = artifact.read_bytes()
    if len(artifact_bytes) != artifact_record["size"] or sha256(artifact_bytes) != artifact_record["sha256"]:
        raise ValueError(f"artifact does not match sealed identity for {profile}")
    expected = images[isa].read_bytes()
    if len(expected) != sizes[isa]:
        raise ValueError(f"incorrect image size for {isa}")
    entry, reader = run_disassembler(objdump, artifact, symbol, FORMATS[profile])
    contents = bytearray()
    for site, raw, _ in reader:
        if len(contents) >= len(expected):
            break
        if int(site, 16) != entry + len(contents):
            raise ValueError(f"instruction bytes are not contiguous in {profile}")
        contents.extend(encoded_bytes(raw, isa))
    if contents != expected:
        raise ValueError(f"linked reader differs from the frozen image for {profile}")
    if os == "linux":
        check_elf(artifact, images[isa], sha256(expected), symbol, len(expected), machine=ELF_MACHINES[isa])
    elif os == "windows":
        check_pe(artifact, images[isa], sha256(expected), symbol, PE_MACHINES[isa])
    else:
        check_macho(objdump, artifact, artifact_bytes, entry, expected)

    call_pattern = re.compile(rf"^(callq|bl|jal)\s+0x([0-9a-f]+)\s+<{symbol}>$")
    if symbol in {"quic_rd8", "quic_rd16"}:
        # Also scan the executable for unregistered direct calls to this symbol.
        all_code = subprocess.check_output([objdump, "-d", artifact], text=True)
        all_calls = {
            int(site, 16) for site, _, asm in INSTRUCTION.findall(all_code)
            if call_pattern.fullmatch(asm.strip())
        }
    calls = set()
    for caller, count in callers.items():
        _, instructions = run_disassembler(objdump, artifact, caller, FORMATS[profile])
        sites = set()
        for address, raw, asm in instructions:
            if f"<{symbol}>" not in asm:
                continue
            match = call_pattern.fullmatch(asm.strip())
            site = int(address, 16)
            if not match or int(match.group(2), 16) != entry or direct_target(isa, site, encoded_bytes(raw, isa)) != entry:
                raise ValueError(f"{caller} does not call the linked leaf in {profile}")
            sites.add(site)
        if len(sites) != count:
            raise ValueError(f"expected {count} distinct call sites in {caller} in {profile}")
        calls.update(sites)
    if symbol in {"quic_rd8", "quic_rd16"} and calls != all_calls:
        raise ValueError(f"unexpected direct calls to {symbol} in {profile}")
    print(f"PASS {profile}: {artifact_record['sha256']}, entry 0x{entry:x}, "
          f"calls {', '.join(hex(site) for site in sorted(calls))}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reader", choices=READERS, default="quic_rd24")
    parser.add_argument("artifact_root", type=Path)
    parser.add_argument("sealed_manifest", type=Path)
    parser.add_argument("manifest_sha256")
    parser.add_argument("objdump", type=Path)
    for isa in IMAGE_SIZES:
        parser.add_argument(f"--{isa}", nargs=2, metavar=("IMAGE", "SHA256"), required=True)
    args = parser.parse_args()
    sizes, callers = READERS[args.reader]
    data = args.sealed_manifest.read_bytes()
    if sha256(data) != args.manifest_sha256:
        raise ValueError("manifest digest mismatch")
    manifest = json.loads(data)
    if sha256(args.objdump.read_bytes()) != manifest["tools"]["llvm-objdump"]:
        raise ValueError("disassembler digest mismatch")
    if set(manifest["artifacts"]) != set(FORMATS):
        raise ValueError("the manifest does not identify the seven supported profiles")
    images = {}
    for isa in IMAGE_SIZES:
        path, digest = getattr(args, isa)
        images[isa] = Path(path)
        if sha256(images[isa].read_bytes()) != digest:
            raise ValueError(f"image digest mismatch for {isa}")
    for profile, record in manifest["artifacts"].items():
        check_profile(args.artifact_root, record, profile, images, args.objdump, args.reader, sizes, callers)


if __name__ == "__main__":
    main()

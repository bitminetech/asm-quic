"""Extract trusted linked text for the transport parameter vector harnesses."""
import re
import subprocess

from check_registered_leaves import INSTRUCTION, instruction_bytes, ranges
from check_put16_linked import check_ranges
from ci_modules import require


def extract(objdump, artifact, target, first, symbol, following):
    _, isa = target.split("-")
    text = subprocess.check_output([objdump, "-d", artifact], text=True)

    def address(name):
        matches = re.findall(rf"^([0-9a-f]+) <{name}>:", text, re.M)
        require(len(matches) == 1, f"expected a unique {name} entry")
        return int(matches[0], 16)

    start, entry, end = map(address, (first, symbol, following))
    require(start < entry < end, "unexpected text order")
    image = bytearray()
    for line in text.splitlines():
        m = INSTRUCTION.fullmatch(line)
        if m and entry <= int(m[1], 16) < end:
            require(int(m[1], 16) == entry + len(image), "instruction gap")
            image.extend(instruction_bytes(m[2].strip(), isa))
            if m[3].strip().startswith("ret"):
                break
    else:
        raise ValueError(f"no decoded return for {symbol}")
    data, regions, relocs, _, page = ranges(objdump, artifact, target, bytes(image), entry,
                                            symbol=symbol)
    offset, = [off + start - base for base, size, off, flags, _ in regions
               if base <= start and end <= base + size and flags == "rx"]
    payload = data[offset:offset + end - start]
    check_ranges(data, regions, relocs, [(start, payload)], page)
    return payload, entry - start, bytes(image)


def stage(path, symbol, payload, delta):
    (path / "core.bin").write_bytes(payload)
    (path / "core.s").write_text(
        f'.text\n.balign 16\n.incbin "core.bin",0,{delta}\n'
        f'.globl {symbol}\n{symbol}:\n.incbin "core.bin",{delta}\n')

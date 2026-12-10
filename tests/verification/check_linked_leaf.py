#!/usr/bin/env python3
"""Development linked-leaf byte, mapping and relocation checks.

All identity inputs are externally pinned. The Mach-O dyld decoding boundary is
LLVM objdump, whose digest is also taken from that pinned manifest. This is not
a theorem, loader-state, instruction-cache or official CI check.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import struct
import subprocess


def require(ok, why):
    if not ok:
        raise ValueError(why)


def module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


def macho(artifact, image, symbol, machine, objdump):
    data = artifact.read_bytes()
    def unpack(fmt, off):
        require(0 <= off <= len(data) - struct.calcsize(fmt), 'truncated Mach-O structure')
        return struct.unpack_from(fmt, data, off)
    magic, cpu, _, filetype, ncmds, cmdsize, _, _ = unpack('<IIIIIIII', 0)
    require(magic == 0xfeedfacf and cpu == machine and filetype == 2, 'unexpected Mach-O header')
    require(32 + cmdsize <= len(data), 'invalid load command extent')
    cursor, segments, sections, symtab, dyld = 32, [], [], None, False
    for _ in range(ncmds):
        cmd, size = unpack('<II', cursor)
        require(size >= 8 and cursor + size <= 32 + cmdsize, 'invalid Mach-O load command')
        if cmd == 0x19:
            _, _, name, va, vs, off, fs, maxp, initp, nsects, _ = unpack('<II16sQQQQiiII', cursor)
            require(size >= 72 + 80 * nsects and off + fs <= len(data), 'invalid segment or sections')
            segments.append((name.rstrip(b'\0'), va, vs, off, fs, maxp, initp))
            for j in range(nsects):
                sect, seg, addr, length, fileoff, _, reloff, nreloc, flags, _, _, _ = unpack('<16s16sQQIIIIIIII', cursor + 72 + 80*j)
                require(nreloc == 0, 'section relocation records are unsupported')
                sections.append((sect.rstrip(b'\0'), seg.rstrip(b'\0'), addr, length, fileoff, flags))
        elif cmd == 2:
            require(symtab is None and size == 24, 'invalid Mach-O symtab command')
            _, _, symoff, nsyms, stroff, strsize = unpack('<IIIIII', cursor)
            require(symoff + 16*nsyms <= len(data) and stroff + strsize <= len(data), 'invalid Mach-O symbols')
            symtab = (symoff, nsyms, stroff, strsize)
        elif cmd in (0x22, 0x80000022):
            require(not dyld and size == 48, 'invalid dyld info command')
            vals = unpack('<IIIIIIIIIIII', cursor)
            for off, length in zip(vals[2::2], vals[3::2]):
                require(not length or (off > 0 and off + length <= len(data)), 'dyld info exceeds file')
            dyld = True
        elif cmd == 0x80000034:
            raise ValueError('chained Mach-O fixups unsupported')
        elif cmd == 0xb:
            require(size >= 80, 'invalid dynamic symbol table command')
            vals = unpack('<' + 'I'*20, cursor)
            require(vals[17] == 0 and vals[19] == 0, 'dynamic symbol relocations unsupported')
        cursor += size
    require(cursor == 32 + cmdsize and symtab is not None and dyld, 'missing supported Mach-O metadata')
    off, count, strings, size = symtab
    matches, names = [], []
    for i in range(count):
        name, typ, section, _, addr = unpack('<IBBHQ', off + 16*i)
        require(name < size, 'bad Mach-O string index')
        end = data.find(b'\0', strings + name, strings + size)
        require(end >= 0, 'unterminated Mach-O name')
        name = data[strings+name:end]
        if typ & 0x0e == 0x0e and section:
            names.append((section, addr))
            if name == symbol.encode('ascii'):
                matches.append((section, addr))
    require(len(matches) == 1, 'expected exactly one Mach-O symbol')
    index, addr = matches[0]
    require(1 <= index <= len(sections), 'invalid symbol section')
    _, segment, base, length, fileoff, flags = sections[index - 1]
    end = addr + len(image)
    require(base <= addr and end <= base + length and fileoff + addr - base + len(image) <= len(data), 'symbol range outside section')
    require(all(a >= end for sec, a in names if sec == index and a > addr), 'symbol range overlaps next symbol')
    require(data[fileoff + addr - base:fileoff + addr - base + len(image)] == image, 'Mach-O bytes differ')
    covered = [p for p in segments if p[0] == segment and p[1] <= addr and end <= p[1] + p[4] and p[3] + addr-p[1] == fileoff+addr-base]
    require(len(covered) == 1 and covered[0][6] & 7 == 5 and not covered[0][5] & 2, 'Mach-O mapping is not read-execute')
    output = subprocess.run([str(objdump), '--macho', '--rebase', '--bind', '--lazy-bind', '--weak-bind', str(artifact)], check=True, text=True, capture_output=True).stdout
    tables, rows = 0, 0
    for line in output.splitlines():
        if line.endswith(' table:'):
            tables += 1
        elif not line.strip() or line.startswith(str(artifact) + ':') or line.lstrip().startswith('segment '):
            continue
        elif line.lstrip().startswith('__'):
            fields = line.split()
            require(len(fields) >= 4 and re.fullmatch(r'0x[0-9a-fA-F]+', fields[2]), 'unrecognized dyld relocation row')
            loc = int(fields[2], 16)
            require(loc + 8 <= addr or loc >= end, 'dyld relocation overlaps helper')
            rows += 1
        else:
            raise ValueError('unrecognized LLVM dyld table output')
    require(tables == 4, 'incomplete LLVM dyld table output')
    return {'address': hex(addr), 'dyld_relocations': rows, 'symbol_size_source': 'externally pinned image length'}



def direct_target(arch, site, raw):
    if arch == 'x86_64':
        code = bytes.fromhex(raw)
        require(len(code) == 5 and code[0] == 0xe8, 'expected x86-64 direct call')
        return site + 5 + int.from_bytes(code[1:], 'little', signed=True)
    require(re.fullmatch(r'[0-9a-f]{8}', raw.strip()), 'expected a 32-bit link instruction')
    word = int(raw, 16)
    if arch == 'arm64':
        require(word >> 26 == 0x25, 'expected ARM64 BL')
        immediate = word & 0x3ffffff
        sign = 1 << 25
        return site + 4 * ((immediate ^ sign) - sign)
    require(arch == 'riscv64' and word & 0xfff == 0xef, 'expected RISC-V JAL to ra')
    immediate = ((word >> 31) << 20) | (((word >> 12) & 0xff) << 12)
    immediate |= (((word >> 20) & 1) << 11) | (((word >> 21) & 0x3ff) << 1)
    sign = 1 << 20
    return site + ((immediate ^ sign) - sign)


def check_callers(objdump, artifact, arch, callers, symbol):
    instruction = re.compile(r'^\s*([0-9a-f]+):\s+([0-9a-f ]+)\t(.+)$', re.MULTILINE)
    target_operand = re.compile(rf'(callq|bl|jal)\s+0x([0-9a-f]+)\s+<{re.escape(symbol)}>')
    def disassemble(name=None):
        arguments = [objdump, '-d']
        if name is not None:
            arguments.append(f'--disassemble-symbols={name}')
        return subprocess.check_output([*arguments, str(artifact)], text=True)

    def address(disassembly, name):
        matches = re.findall(rf'^([0-9a-f]+) <{re.escape(name)}>:$', disassembly, re.MULTILINE)
        require(len(matches) == 1, f'expected one linked symbol {name}')
        return int(matches[0], 16)

    candidate = address(disassemble(symbol), symbol)
    calls = {}
    for caller, count in callers.items():
        caller_code = disassemble(caller)
        caller_entry = address(caller_code, caller)
        sites = []
        for offset, raw, assembly in instruction.findall(caller_code):
            if f'<{symbol}>' not in assembly:
                continue
            match = target_operand.fullmatch(assembly.strip())
            site = int(offset, 16)
            require(match and int(match[2], 16) == candidate and site >= caller_entry
                    and direct_target(arch, site, raw) == candidate,
                    f'{caller} does not directly call the linked {symbol} entry')
            sites.append(site)
        require(len(sites) == count, f'expected {count} direct calls from {caller} to {symbol}')
        calls[caller] = sites
    all_sites = [int(site, 16) for site, _, assembly in instruction.findall(disassemble())
                 if target_operand.fullmatch(assembly.strip())]
    expected = sorted(site for sites in calls.values() for site in sites)
    require(sorted(all_sites) == expected and len(set(expected)) == len(expected),
            f'unexpected direct calls to {symbol}')
    return hex(candidate), {name: [hex(site) for site in sites] for name, sites in calls.items()}


def check_caller(objdump, artifact, arch, caller, symbol):
    entry, calls = check_callers(objdump, artifact, arch, {caller: 1}, symbol)
    return {'entry': entry, 'caller': caller, 'call_site': calls[caller][0]}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ('manifest', 'manifest_sha256', 'artifact_root', 'target', 'image', 'image_sha256', 'symbol', 'objdump'):
        ap.add_argument('--' + key.replace('_', '-'), required=True)
    caller_group = ap.add_mutually_exclusive_group()
    caller_group.add_argument('--caller', help='require exactly one direct call from this linked symbol')
    caller_group.add_argument('--call-count', action='append', nargs=2, metavar=('CALLER', 'COUNT'),
                              help='verify the listed callers and their exact direct call counts')
    a = ap.parse_args()
    manifest_bytes = Path(a.manifest).read_bytes()
    require(hashlib.sha256(manifest_bytes).hexdigest() == a.manifest_sha256, 'manifest digest mismatch')
    manifest = json.loads(manifest_bytes)
    require(a.target in manifest['artifacts'], 'target missing from manifest')
    info = manifest['artifacts'][a.target]
    artifact = Path(a.artifact_root) / info['path']
    data = artifact.read_bytes()
    require(len(data) == info['size'] and hashlib.sha256(data).hexdigest() == info['sha256'], 'artifact identity mismatch')
    image_path = Path(a.image)
    image = image_path.read_bytes()
    require(hashlib.sha256(image).hexdigest() == a.image_sha256 and len(image) > 0, 'image identity mismatch')
    require(hashlib.sha256(Path(a.objdump).read_bytes()).hexdigest() == manifest['tools']['llvm-objdump'], 'objdump identity mismatch')
    root = Path(__file__).resolve().parents[1] / 'runner'
    osname, arch = a.target.split('-')
    if osname == 'linux':
        elf = module(root / 'check_put16_arm64_image.py', 'leaf_elf')
        elf.check(artifact, image_path, a.image_sha256, a.symbol, len(image), 0, len(image), {'x86_64': 62, 'arm64': 183, 'riscv64': 243}[arch])
        result = {'format': 'ELF', 'target': a.target}
    elif osname == 'windows':
        pe = module(root / 'check_put16_arm64_pe.py', 'leaf_pe')
        pe.check_image(artifact, image_path, a.image_sha256, a.symbol, {'x86_64': 0x8664, 'arm64': 0xaa64}[arch])
        result = {'format': 'PE', 'target': a.target}
    elif osname == 'macos':
        result = macho(artifact, image, a.symbol, {'x86_64': 0x01000007, 'arm64': 0x0100000c}[arch], Path(a.objdump))
        result.update(format='Mach-O', target=a.target)
    else:
        raise ValueError('unsupported target')
    if a.caller is not None:
        result.update(check_caller(a.objdump, artifact, arch, a.caller, a.symbol))
    if a.call_count is not None:
        callers = {name: int(count) for name, count in a.call_count}
        require(len(callers) == len(a.call_count) and all(n > 0 for n in callers.values()),
                'expected distinct caller names with positive counts')
        entry, calls = check_callers(a.objdump, artifact, arch, callers, a.symbol)
        result.update(entry=entry, call_sites=calls)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, KeyError, struct.error, subprocess.CalledProcessError) as exc:
        raise SystemExit('linked leaf check failed: ' + str(exc))

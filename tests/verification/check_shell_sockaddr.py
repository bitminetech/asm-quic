#!/usr/bin/env python3
"""Check the frozen quic_shell_sockaddr images and linked direct call sites."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'runner'))
from check_linked_leaf import macho
from check_rd24_linked import (
    ELF_MACHINES, FORMATS, INSTRUCTION, PE_MACHINES, check_elf, check_pe,
    direct_target, encoded_bytes, run_disassembler,
)

MANIFEST_SHA = 'b51fbd96b91e2426b424d6e0ef577e1e6aa99cc577c325c27bf7c64331554024'
IMAGES = {
    'linux-x86_64': (87, 'db3e9582675f31f740dfd3c332af3ae50bdece817d336011190096203427630e'),
    'linux-arm64': (104, '309057b2509c9ff7cdcdca0995298b58ff84d3a12d4ef53abb4d23c043c1d866'),
    'linux-riscv64': (92, '9e3c71cbf2e460a67081520f2aa005498f9d988245a836c2e67462c08259be9e'),
    'windows-x86_64': (87, 'a127189e39caa8e420413c411019ca137fd8d319459bed1551ac60f7127193ff'),
    'windows-arm64': (104, 'a0a391178b679a79e03a92e2f54be0cfc5c905d7fe4103114557197864486308'),
    'macos-x86_64': (91, '02afef7cbf95b45dfa3e217333e95b297d6183292afed0446ef8deb2f29f04da'),
    'macos-arm64': (120, '72d28264b4bcfd51aceaea7e74600e28fc52f559647767d2a7ec751adb1db684'),
}
ELF_CALLER_SIZES = {'x86_64': (376, 142), 'arm64': (412, 192), 'riscv64': (324, 166)}
MACH_MACHINES = {'x86_64': 0x01000007, 'arm64': 0x0100000C}
HELPER = 'quic_shell_sockaddr'
CALLERS = ('quic_shell_bind', 'quic_shell_send')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_span(entry, instructions, isa, length):
    data = bytearray()
    for site, raw, _ in instructions:
        if len(data) >= length:
            break
        if int(site, 16) != entry + len(data):
            raise ValueError('noncontiguous disassembly')
        data.extend(encoded_bytes(raw, isa))
    if len(data) != length:
        raise ValueError('span does not end at an instruction boundary')
    return bytes(data)


def direct_calls(instructions, isa, callee):
    calls = {}
    for address, raw, _ in instructions:
        site = int(address, 16)
        try:
            code = encoded_bytes(raw, isa)
            target = direct_target(isa, site, code)
        except ValueError:
            continue
        if target == callee:
            calls[site] = len(code)
    return calls


def mapped(artifact, image, symbol, os, isa, objdump, symbol_size):
    data = image.read_bytes()
    if os == 'linux':
        check_elf(artifact, image, digest(data), symbol, len(data), 0,
                  symbol_size, ELF_MACHINES[isa])
    elif os == 'windows':
        check_pe(artifact, image, digest(data), symbol, PE_MACHINES[isa])
    else:
        macho(artifact, data, symbol, MACH_MACHINES[isa], objdump)


def check_profile(root, objdump, profile, record, image):
    size, expected = IMAGES[profile]
    os, isa = profile.split('-')
    artifact = root / record['path']
    data = artifact.read_bytes()
    if len(data) != record['size'] or digest(data) != record['sha256']:
        raise ValueError(f'artifact seal mismatch for {profile}')
    pinned = image.read_bytes()
    if len(pinned) != size or digest(pinned) != expected:
        raise ValueError(f'image seal mismatch for {profile}')
    entry, instructions = run_disassembler(objdump, artifact, HELPER, FORMATS[profile])
    if read_span(entry, instructions, isa, size) != pinned:
        raise ValueError(f'helper bytes differ for {profile}')
    mapped(artifact, image, HELPER, os, isa, objdump, size)

    all_code = subprocess.check_output([objdump, '-d', artifact], text=True)
    all_calls = direct_calls(INSTRUCTION.findall(all_code), isa, entry)
    call_sites = {}
    with tempfile.TemporaryDirectory() as scratch:
        for index, caller in enumerate(CALLERS):
            symbol = '_' + caller if os == 'macos' else caller
            caller_entry, code = run_disassembler(objdump, artifact, symbol, FORMATS[profile])
            calls = direct_calls(code, isa, entry)
            if len(calls) != 1:
                raise ValueError(f'expected one direct call in {caller} for {profile}')
            site, width = next(iter(calls.items()))
            prefix_length = site - caller_entry + width
            if prefix_length < width:
                raise ValueError(f'call precedes its caller entry for {profile}')
            prefix = Path(scratch) / (caller + '.bin')
            prefix.write_bytes(read_span(caller_entry, code, isa, prefix_length))
            size = ELF_CALLER_SIZES[isa][index] if os == 'linux' else None
            mapped(artifact, prefix, symbol, os, isa, objdump, size)
            call_sites[site] = width
    if call_sites != all_calls:
        raise ValueError(f'direct call inventory mismatch for {profile}')
    print(f'PASS {profile}: entry {entry:#x}, call sites {sorted(hex(site) for site in call_sites)}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('artifact_root', type=Path)
    parser.add_argument('manifest', type=Path)
    parser.add_argument('image_dir', type=Path)
    parser.add_argument('objdump', type=Path)
    args = parser.parse_args()
    raw = args.manifest.read_bytes()
    if digest(raw) != MANIFEST_SHA:
        raise ValueError('shell-loop manifest digest mismatch')
    manifest = json.loads(raw)
    if digest(args.objdump.read_bytes()) != manifest['tools']['llvm-objdump']:
        raise ValueError('disassembler digest mismatch')
    if set(manifest['artifacts']) != set(IMAGES):
        raise ValueError('expected exactly the seven supported profiles')
    for profile, record in manifest['artifacts'].items():
        check_profile(args.artifact_root, args.objdump, profile, record,
                      args.image_dir / (profile + '.bin'))


if __name__ == '__main__':
    main()

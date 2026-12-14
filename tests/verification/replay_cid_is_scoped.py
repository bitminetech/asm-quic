"""Run from the remote CID proof directory with a committed candidate in src/."""

from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import os
import re
import subprocess
import sys
import tarfile

home = Path.home()
task = Path.cwd()
trusted = task.parent / 'trusted'
lean = home / '.cache/asm-lean/lean-4.29.1/bin'
profile = sys.argv[1]
isa, cache_name, seal_name, seal_sha = {
    'reference': ('Reference', 'arm64-f237434', 'reference-1de8cfe', '155c28b62e440cb9cf37e2bff61bbfaad7fa024ac6a09b43a6504179573f8d65'),
    'arm': ('ARM64', 'arm64-f237434', 'arm-equal-5d7d146', '820366a2da10cf0fb97b113a5dd25e9033e586e17dcd196158e9b9bb37bf6722'),
    'x86': ('X86_64', 'x86-3a1ce9d', 'x86-equal-b47523d', '9f861d9568fff461ceee84c9a7e0e3262ec85e8e8df04fa5ce90e75905c8495d'),
    'rv': ('RISCV64', 'riscv64-4d891dd', 'rv-equal-b47523d', '0edf45af4f16b4efdef12af7b467025dd3fad7c68f7585800aa8d72a0dbcbc5e'),
}[profile]
if profile != 'reference':
    seal_name = 'aligned-ea1925a'
    seal_sha = 'e842f311e4b264ecb728b8a05725ad94964524b0beaac419f23ba920b7997965'
suffix = isa if profile == 'reference' else f'{isa}Baseline'
expected_module = f'Expected.QuicCidIs{suffix}'
proof_module = f'Proofs.QuicCidIs{suffix}'
cache = trusted / f'put24-{cache_name}/oleans'
seal = trusted / f'cid-is-{seal_name}/source.tar'
work = Path(mkdtemp(prefix=f'fresh-{profile}-', dir=task))
print(f'Replay directory {work.name}', flush=True)
assert sha256(seal.read_bytes()).hexdigest() == seal_sha
with tarfile.open(seal) as snapshot:
    snapshot.extractall(work, filter='data')
frozen = work / 'lean'
sealed_out = work / 'sealed'
proof_out = work / 'candidate'
oleans = work / 'oleans'
ethlib = trusted / 'ethlib-c8ebfed'
overlay = task.parent / 'quic_equal/final-replay.pygxkK'
compat = overlay / 'EthLib/Base/Bytes.lean'
assert sha256(compat.read_bytes()).hexdigest() == '56f4cb6b2cd7f5901af393bc15ea7ac13bb59a668ca7802beb9307522174a5ef'
assert sha256((ethlib / 'EthLib/Base/Bytes.lean').read_bytes()).hexdigest() == '2dfdb04016ba5e7516e3740e99ff9f2238c572e3df3896c851376bf35481984b'
assert sha256((task / 'CheckScoped.lean').read_bytes()).hexdigest() == '3a18ac7be0aee88c0053151103d1d827284d8b711ab9aa476da7caa145496d08'
env = os.environ | {'LEAN_PATH': os.pathsep.join(map(str, [oleans, cache])),
                    'PATH': str(lean) + os.pathsep + os.environ['PATH']}
seen = set()

def run(utility, *args):
    subprocess.run([str(lean / utility), *map(str, args)], env=env, cwd=work, check=True)

def build(module, pinned):
    if module in seen:
        return
    relative = Path(*module.split('.')).with_suffix('.lean')
    source = frozen
    where = sealed_out
    if module.startswith('EthLib.'):
        source = overlay if module == 'EthLib.Base.Bytes' else ethlib
        src = source / relative
        sealed_src = frozen / 'Imports/ethlib' / relative
        if sealed_src.exists() and module != 'EthLib.Base.Bytes':
            assert sealed_src.read_bytes() == (ethlib / relative).read_bytes()
    else:
        src = frozen / relative
        if not src.is_file():
            source = task / 'src'
            src = source / relative
            where = proof_out
            if pinned:
                assert not src.exists(), f'unsealed dependency {module}'
    if not src.is_file():
        return
    seen.add(module)
    for line in src.read_text().splitlines():
        match = re.fullmatch(r'(?:public )?(?:meta )?import ([\w. ]+)', line)
        if match:
            for dep in match[1].split():
                build(dep, pinned or where == sealed_out)
    out = oleans / relative.with_suffix('.olean')
    out.parent.mkdir(parents=True, exist_ok=True)
    print(f'Build {module}', flush=True)
    run('lean', '-j', 2, '-M', 6000, '-s', 262144, '-t', 0, '-R', source, '-o', out, src)

run('lean', '--version')
build(expected_module, pinned=True)
pinned_outputs = {path: sha256(path.read_bytes()).hexdigest() for path in oleans.rglob('*.olean')}
assert not (oleans / Path(*proof_module.split('.')).with_suffix('.olean')).exists()
build(proof_module, pinned=False)
assert all(sha256(path.read_bytes()).hexdigest() == digest for path, digest in pinned_outputs.items())
if profile == 'reference':
    run('lean', '--run', task / 'CheckScoped.lean', proof_module, expected_module,
        'Quic.CidIs.referenceCorrect', 'Quic.CidIs.ReferenceExpected')
    run('leanchecker', '--fresh', proof_module)
    print(f'PASS fresh kernel check {proof_module}', flush=True)
    run('lean', '--run', task / 'QuicCidIsVectors.lean')
    sys.exit(0)

for name in ('Linux',) if profile == 'rv' else ('Linux', 'Windows', 'Macos'):
    prefix = f'Quic.CidIs.{isa}'
    run('lean', '--run', task / 'CheckScoped.lean', proof_module, expected_module,
        f'{prefix}.{name.lower()}_equal', f'{prefix}.{name}Equal')
run('leanchecker', '--fresh', proof_module)
print(f'PASS fresh kernel check {proof_module}', flush=True)

image_expr, platform_names = {
    'arm': ('Quic.Equal.ARM64.words.flatMap fun w => (List.range 4).map (fun i => UInt8.ofNat (w.toNat >>> (8*i)))',
            ['linux-arm64', 'windows-arm64', 'macos-arm64']),
    'x86': ('Quic.Equal.X86_64.image', ['linux-x86_64', 'windows-x86_64', 'macos-x86_64']),
    'rv': ('Quic.Equal.RISCV64.imageBytes.map UInt8.ofBitVec', ['linux-riscv64']),
}[profile]
unit = {'arm': 'registered .linux', 'x86': 'registered .linux', 'rv': 'registered'}[profile]
inputs = '[' + ', '.join(f'"{name}"' for name in platform_names) + ']'
image_check = work / 'ImageCheck.lean'
image_check.write_text(f"""import {expected_module}
def main : IO Unit := do
  let expected := (Quic.CidIs.{isa}.{unit}).image
  let expectedTail : List UInt8 := {image_expr}
  for name in {inputs} do
    let bytes ← IO.FS.readBinFile ("{trusted / 'quic-cid-is-images-ea1925a'}/" ++ name ++ ".bin")
    let callee ← IO.FS.readBinFile ("{trusted / 'quic-cid-is-images-ea1925a'}/" ++ name ++ "-equal.bin")
    unless bytes.data.toList == expected && callee.data.toList == expectedTail do
      throw (IO.userError s!"linked image mismatch at {{name}}")
    IO.println s!"PASS exact modeled entry and callee bytes {{name}}"
""")
run('lean', '--run', image_check)

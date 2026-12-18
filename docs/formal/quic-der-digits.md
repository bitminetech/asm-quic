# DER decimal field verification

`quic_der_digits` takes a byte-span pointer, a pointer to its little-endian
64-bit length, and a pointer to a separate 64-bit output word. All three
bases are eight-byte aligned. It returns status zero and writes the decimal value modulo
2⁶⁴, or the all-ones word at the first malformed byte. An empty span
produces zero. The caller supplies the readable extent independently of
the length word and bounds the length by that extent, owns the output through return, and maintains separation
from the input, code, stack and return site. Concurrent calls may share
stable read-only inputs and require separate writable output words.
[Function contract](../reference/certificates.md#function-quic_der_digits)

The independent reference at revision
`b0d4c18e` adapts `EthLib.Networking.Libp2p.Tls.decimal` from ETHLIB
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The repository lock records
the extracted declarations, original source hashes and extraction
hashes. The extraction retains both error types and the decimal
declaration. `Quic.DerDigits.reference_correct` connects its result to
the recursive numerical requirement for every list of bytes.
[Reference](../../lean/Reference/QuicDerDigits.lean)
[ETHLIB lock](../../lean/Imports/ethlib.lock.json)
[Reference proof](../../lean/Proofs/QuicDerDigitsReference.lean)

| ISA | Profiles | Expected type | Proof | Instruction bound |
| --- | --- | --- | --- | --- |
| ARM64 | Linux, Windows, macOS | [ARM64 baseline](../../lean/Expected/QuicDerDigitsARM64Baseline.lean) | [ARM64 equal](../../lean/Proofs/QuicDerDigitsARM64.lean) | `9*n + 6` |
| x86-64 | Linux, Windows, macOS | [x86-64 baseline](../../lean/Expected/QuicDerDigitsX86_64Baseline.lean) | [x86-64 equal](../../lean/Proofs/QuicDerDigitsX86_64.lean) | `11*n + 7` |
| RV64GC | Linux | [RV64GC baseline](../../lean/Expected/QuicDerDigitsRISCV64Baseline.lean) | [RV64GC equal](../../lean/Proofs/QuicDerDigitsRISCV64.lean) | `9*n + 8` |

Each proof covers fetched execution through the first return to the
caller, one length read, byte reads through the first malformed byte or
the extent, one output write, and the core ABI frame. x86-64 also reads
the return word and retires the stack pop. ARM64 and RV64GC use their
link registers and leave the stack pointer unchanged. The function has
zero callees and makes zero OS calls. The ABI and memory results apply
to arbitrary prior output and surrounding bytes.

The supported entry conditions assume that the loader establishes the
exact executable mapping, stable access permissions, the mapped
continuation and the specified CPU profile. The x86-64 ISA memory model
uses flat virtual bytes. Its range and frame proofs rely on the
platform to supply ordinary RAM and readable, writable or executable
pages as applicable. ARM64 models the access permissions. RV64GC uses
the pinned Sail decoder, fetch, translation and ordinary RAM
load/store paths. Its platform boundary grants stable translation,
protected code and input reads, and an eight-byte write lease. The
loader supplies the contiguous physical output and excludes output
synonyms in the surrounding virtual memory projection. A caller must
supply valid borrows until return. The leaf proof uses those conditions. The linked caller audit checks
the staged argument setup and return continuation at each direct call
site.

The trace and timing comparison treats the certificate bytes, length,
addresses and continuation as public. The key excludes prior output
bytes, surrounding memory and register contents outside the public
arguments and stack or return addresses. Equality is for the
architectural instruction and access trace and its modeled charges.
No physical cycle or microarchitectural claim is registered.

## Linked executable evidence

The exact assembly revision is
`9f27bd88a9b0235d0920f6070f4f736f4321d1a3`. Paths below are relative to
the verification server's evidence root.

| Artifact | SHA-256 |
| --- | --- |
| `trusted/artifacts-9f27bd8/runners.json` | `32d6a8a5e2715206e372e5598544c2d634524c893c934e2f8098246d98082ce8` |
| `integration/quic-der-digits-staging-linked-9f27bd8.json` | `c0015281a81673d3297f0b16fa9601eecfc2f0126d88fbe6cf0bade92fa9ec9b` |
| `quic-der-digits-aligned-agent/linked-check.log` | `ef06323bed6e4d1f14323188375cab0c3cd80d34ca8bd769efc6ac99643863ad` |

| Runner | Linked entry | Leaf bytes |
| --- | --- | ---: |
| Linux ARM64 | `0x24a270` | 60 |
| Windows ARM64 | `0x1400143d0` | 60 |
| macOS ARM64 | `0x10000b120` | 60 |
| Linux x86-64 | `0x239d60` | 54 |
| Windows x86-64 | `0x140015bb0` | 54 |
| macOS x86-64 | `0x10000b6e0` | 54 |
| Linux RV64GC | `0x4ff30` | 42 |

The archived runners above have seven direct calls from `quic_der_time`. The linked
audit checks the caller prologue, exact 2- or 4-byte staging from the
wire cursor, three distinct aligned stack buffers, call targets,
continuations, leaf instruction partition, local branches, executable
mapping and relocation overlap. The two wire formats check their
lengths before reading any field. x86-64 stages at `rsp + 24`, ARM64
at `sp + 112` and RV64GC at `sp + 128`. The RV64GC fetch extent adds two NOP
bytes beyond the function symbol because the aligned return fetch reads
four bytes. The independently pinned runner manifest records the linker
and decoder tool identities. The static checks rely on LLVM objdump and
the linked-image readers for ELF, PE and Mach-O. Runtime code placement
and protection remain loader obligations.

## Current caller

The [certificate time reader](../reference/certificates.md#function-quic_der_time)
uses one direct call site in a six-iteration loop. It stages a two- or
four-byte year and five two-byte fields. The byte span starts at stack
offset 8 on x86-64, 104 on ARM64 and 120 on RV64GC. The count precedes
the span and successive result words follow it. The [active binding](../../tests/verification/check_certificate_leaves.py)
checks the aligned arguments, call instruction and continuation. The
[expected addresses](../../lean/Expected/QuicDerDigitsBaseline.lean)
refer to this loop. The seven-site replay below describes its earlier
sealed build.

## Replay and vectors

The aligned entry conditions and linked positions are registered at
`3b5e42b81801036f084ab84760910a97badf4f47`.

| Independent source archive | SHA-256 |
| --- | --- |
| `trusted/der-digits-aligned-arm-3b5e42b/source.tar` | `07ee703da1c1eac2f7ac9a3d125a2c311b47629c9558391105d20df52f1866d2` |
| `trusted/der-digits-aligned-x86-3b5e42b/source.tar` | `627be88d9388fc507c75a9286c604e7308e042379b0dd3e73e9cf7ec235a0443` |
| `trusted/der-digits-aligned-rv-3b5e42b/source.tar` | `f67c13606035130c9f0c65074db2bcabd23e918bf83f950572e4cd8b65060567` |
| `trusted/der-digits-reference-b0d4c18/source.tar` | `2dd6b2f907231cc61afc08f7b791b6b95782b4dadf817e53e5ce8138324b96fc` |

The [scoped replay](../../tests/verification/replay_der_digits_scoped.sh)
rebuilds the expected definitions from independent source archives
before compiling the candidate proofs, and checks the ETHLIB declarations
against the pinned upstream snapshot. It records hashes of the
expected artifacts and checks those artifacts again after the candidate
build. It runs `CheckScoped`, fresh kernel checking and exact linked
byte comparisons. All seven `equal` statements passed with only
`propext`, `Quot.sound` and `Classical.choice` in their axiom closures.
The reference proof depends on `propext`. The ISA inputs are the pinned
ARM64 `f237434`, x86-64 `3a1ce9d` and RV64GC `4d891dd` closures,
with Lean 4.29.1.

```sh
python3 -B -E tests/verification/check_der_digits_linked.py "$evidence_root" "$llvm_objdump"
for isa in arm64 x86_64 riscv64; do
  bash tests/verification/replay_der_digits_scoped.sh "$isa" "$evidence_root" "$lean_bin"
done
```

| Server log in `quic-der-digits-aligned-agent/` | SHA-256 |
| --- | --- |
| `scoped-arm64.log` | `eb578a7c64621b1c627cca2909d23d3c1d4efecd8a7cbda534a0b6ab4a8b944d` |
| `scoped-x86_64.log` | `7c2e31531d37f79c02f552a307a49af3b04f2815cb7b6fc677d407da8a0bc` |
| `scoped-riscv64.log` | `9e79c0f64db938f90c95c4bd1b0b1c1b56c9b0b283f141a5412d7cae8f07d848` |

The runner and loop suites passed on Linux x86-64, ARM64 and RV64GC,
and on macOS ARM64. The exact leaf bytes from each of the seven linked
artifacts passed 75,584 focused calls using the core ABI in the linked
image harness. The fixture covers all 65,536 byte pairs, all 10,000
four-digit decimal fields, and 12 boundary cases at four aligned offsets.
It checks status, output canaries, input bytes and the length word.
The Lean reference passed the same numerical cases.
[Run fixture](../../tests/runner/der-digits/vectors.c)
[Lean reference vectors](../../tests/runner/lean/QuicDerDigitsVectors.lean)

| Focused evidence | SHA-256 |
| --- | --- |
| `integration/focused-images-9f27bd8/quic_der_digits.log` | `2c9d2bf6ddac6080fe553604226a52c9af75c82d9bc0020128a1641b55f752a5` |

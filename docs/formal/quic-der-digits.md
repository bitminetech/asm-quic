# DER decimal field verification

`quic_der_digits` takes a byte-span pointer, an aligned pointer to its
little-endian 64-bit length, and an aligned pointer to a separate 64-bit
output word. It returns status zero and writes the decimal value modulo
2⁶⁴, or the all-ones word at the first malformed byte. An empty span
produces zero. The caller supplies the readable extent independently of
the length word, owns the output through return, and maintains separation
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
supply valid borrows until return. The leaf proof consumes those
conditions, and the linked caller audit checks the argument setup and
return continuation at each direct call site.

The trace and timing comparison treats the certificate bytes, length,
addresses and continuation as public. Equality is for the
architectural instruction and access trace and its modeled charges.
No physical cycle or microarchitectural claim is registered.

## Linked executable evidence

The exact assembly revision is
`9ef7df8a3ce2553045e5bdf8852f0d334cd928dc`. Paths below are relative to
the verification server's evidence root.

| Artifact | SHA-256 |
| --- | --- |
| `trusted/artifacts-9ef7df8/runners.json` | `6cd6e874acbe4175736d46b6859b69c85137d4b76ab4d5a8ca2fe40bdcce7f7f` |
| `integration/quic-der-digits-linked-9ef7df8.json` | `149981c87f20d04b0e76bec323652b16a64915f5a1f77181370f0540b14f6537` |
| `quic-der-digits-agent/linked-check.log` | `a81453485bfa651f3b1a16305d83295a80e09a64b245a238b927793f10576f13` |

| Runner | Linked entry | Leaf bytes |
| --- | --- | ---: |
| Linux ARM64 | `0x24a800` | 60 |
| Windows ARM64 | `0x1400143e0` | 60 |
| macOS ARM64 | `0x10000b130` | 60 |
| Linux x86-64 | `0x23a370` | 54 |
| Windows x86-64 | `0x140015b40` | 54 |
| macOS x86-64 | `0x10000b670` | 54 |
| Linux RV64GC | `0x50690` | 42 |

Each runner has seven direct calls from `quic_der_time`. The linked
audit checks the argument instructions, call bytes, targets,
continuations, leaf instruction partition, local branches, executable
mapping and relocation overlap. The RV64GC fetch extent adds two NOP
bytes beyond the function symbol because the aligned return fetch reads
four bytes. The independently pinned runner manifest records the linker
and decoder tool identities. The static checks rely on LLVM objdump and
the linked-image readers for ELF, PE and Mach-O. Runtime code placement
and protection remain loader obligations.

## Replay and vectors

The [scoped replay](../../tests/verification/replay_der_digits_scoped.sh)
rebuilds the expected definitions from independent source archives
before compiling the candidate proofs. It records hashes of the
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

| Server log in `quic-der-digits-agent/` | SHA-256 |
| --- | --- |
| `scoped-arm64.log` | `cb5224b69f18e6c02050c3e3dd4e1df85f25533c4df5e4866814731964a8317e` |
| `scoped-x86_64.log` | `5f763a48862a7effbdb0275d82a2910a7d66bd60f3b4db40fa906bdaed5999ad` |
| `scoped-riscv64.log` | `2c45d3a2a1adffe1e95410e9bda41681efce4aee4d41044fb26fb11893461658` |

Each of the three Linux profiles and macOS ARM64 passed the runner
and loop suites and 75,632 focused calls. The focused fixture checks
all 65,536 byte pairs, all 10,000 four-digit fields, and 12 boundary
cases at eight input offsets. It checks status, output canaries,
input bytes and the length word. The Lean reference passed the same
numerical oracles. The Windows builds and macOS x86-64 have linked
artifact and proof evidence for this revision. Native runtime evidence
recorded here covers the four runnable profiles above.
[Run fixture](../../tests/runner/der-digits/vectors.c)
[Lean reference vectors](../../tests/runner/lean/QuicDerDigitsVectors.lean)

| Focused log in `quic-der-digits-agent/focused-9ef7df8/` | SHA-256 |
| --- | --- |
| `linux-arm64.log` | `72cf8e64ea8772f0133d32e6b5b80e1a93f726d19087dbb8af89a7aacfad309c` |
| `linux-x86_64.log` | `8549ed09da06c3c2805718710ce27ce06f596735a079ed159852a25e02d64161` |
| `linux-riscv64.log` | `6863ad2e9e853228502199d0ae58010f4fec629b8288b3a741fe60e0818b104c` |
| `macos-arm64.log` | `340c83f6d26979d70263445974ee4e666a7cce250c2e0c7cdf2adbfb9d7133e3` |

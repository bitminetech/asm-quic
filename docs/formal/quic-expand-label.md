# QUIC HKDF-Expand-Label

The [reference](../../lean/Reference/QuicExpandLabel.lean) serializes the
requested length as two big-endian bytes, prefixes the label with
`tls13 ` and encodes both variable fields with one-byte lengths. The
[memory contract](../../lean/Expected/QuicExpandLabelMemory.lean) reads
the inputs in the entry state. The [baseline](../../lean/Expected/QuicExpandLabelRegistered.lean)
requires termination and a shared trace for pairs with equal public inputs.

| Expected statement | Proof of `equal` | Code bytes | Stack with calls | Step bounds before, inside and after Expand |
| --- | --- | ---: | ---: | --- |
| [x86-64](../../lean/Expected/QuicExpandLabelX86_64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicExpandLabelX86_64Registered.lean) | 530 | 1,440 | 155 + 95,000 + 91 |
| [ARM64](../../lean/Expected/QuicExpandLabelARM64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicExpandLabelARM64Registered.lean) | 568 | 1,408 | 263 + 48,294 + 110 |
| [RISC-V](../../lean/Expected/QuicExpandLabelRISCV64Registered.lean) | [Linux](../../lean/Proofs/QuicExpandLabelRISCV64Registered.lean) | 552 | 1,520 | 792 + 90,000 + 488 |

## Entry and ownership

The caller establishes the [x86-64](../../lean/Expected/QuicExpandLabelX86Entry.lean),
[ARM64](../../lean/Expected/QuicExpandLabelARM64Entry.lean) or
[RISC-V](../../lean/Expected/QuicExpandLabelRISCV64Entry.lean) entry
conditions. These include independent accessible spans, code placement,
stack alignment, available memory, permissions and the core ABI. x86-64
requires canonical addresses, a clear direction flag, the seventh argument
in r10, 1,432 bytes below SP and the incoming eight-byte return slot.
RISC-V requires ordinary RAM with stable translations, the compressed
extension and the specified fetch and data grants.

Labels and contexts each admit zero through 32 bytes. Output admits zero
through 64 bytes. The wrapper stages the secret and encoded info in
56-byte and 104-byte ByteLists with 24-byte headers. The longest encoding
uses 74 data bytes. The last copy reads from a private result buffer, so
the destination may alias any input. The end pointer is computed modulo
2^64. No error path, callbacks, OS operations or pending accesses arise.
Concurrent callers must exclude all other users from their stack and
output. They may share stable read-only inputs. The caller retains
ownership and must protect all private bytes after return.

## Observations

The public values are the addresses and lengths, stack pointer and return
address, with a shared placement on RISC-V. The secret, label and context
contents, prior output, private temporaries and result bytes can differ.
Paired execution gives equal modeled observations through the copies,
Expand, HMAC and SHA-256. Each timing function of that trace therefore
agrees, assuming the declared instruction timing model. This excludes
physical leakage and speculation. The caller controls preparation,
invocation timing and the use of derived material.

[Sample proofs](../../lean/Proofs/QuicExpandLabelRegistered.lean) cover
every admitted length triple, including null empty spans, output aliasing
the secret and two distinct secret inputs. They establish buffer
geometry and reference size. Loaded machine states and permissions
remain obligations of the platform and each caller.

## Binding and validation

The [checker](../../tests/verification/check_expand_label_linked.py)
checks ten incoming call windows, three copy sites on x86-64 and ARM64
or four on RISC-V, and the Expand call. It requires the matching copy
record and the six [linked crypto images](../models/hkdf-dependency.md).
RISC-V also binds two bytes of fetch padding. The Windows call
displacements differ from those on Linux and macOS. Lean proves the
targets under a common slide. The loader must preserve the verified
images, offsets and permissions. LLVM tools, the artifact reader and
registration scripts are trusted for image extraction and comparison.

The [Lean generator](../../tests/verification/QuicExpandLabelReferenceVectors.lean)
covers all label and context length pairs and every output length at
boundary sizes. The [harness](../../tests/verification/quic_expand_label_vectors.c)
checks the end pointer and all 256 arena bytes for 3,429 records at 16
layouts per target. Linux executes the linked core natively or under
QEMU. Tests of macOS and Windows execute the portable linked code slices
on Linux and exclude native loader behavior.

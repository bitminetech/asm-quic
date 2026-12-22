# QUIC Derive-Secret

The [reference](../../lean/Reference/QuicDeriveSecret.lean) hashes the
entry transcript and uses that digest as the context for a 32-byte
expansion. The [memory contract](../../lean/Expected/QuicDeriveSecretMemory.lean)
specifies both writes, including the result when the destination overlaps
the secret or label. The [baseline](../../lean/Expected/QuicDeriveSecretRegistered.lean)
requires a terminating execution and a shared trace for every pair of
admitted states with equal public data.

| Expected statement | Proof of `equal` | Code bytes | Stack with calls | Wrapper, TLS hash and expansion step bounds |
| --- | --- | ---: | ---: | --- |
| [x86-64](../../lean/Expected/QuicDeriveSecretX86_64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicDeriveSecretX86_64Registered.lean) | 91 | 1,536 | 29 + (18 + Native.steps n) + 95,246 |
| [ARM64](../../lean/Expected/QuicDeriveSecretARM64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicDeriveSecretARM64Registered.lean) | 112 | 1,504 | 28 + (17 + Native.budget n) + 48,667 |
| [RISC-V](../../lean/Expected/QuicDeriveSecretRISCV64Registered.lean) | [Linux](../../lean/Proofs/QuicDeriveSecretRISCV64Registered.lean) | 96 | 1,632 | 43 + (32 + Native.budget n) + 91,280 |

Here `n` is the transcript count at TLS offset 720. The payload starts
at offset 728. The SHA-256 bounds in the table are ISA-specific. The
total is at most 710,000 modeled instructions for every count through 7,440.

## Entry and ownership

The caller supplies the [buffers](../reference/tls.md#function-quic_derive_secret)
and establishes the core ABI and the relevant entry and memory conditions.

| ISA | Entry conditions | Resource grants and execution |
| --- | --- | --- |
| x86-64 | [rbp holds TLS](../../lean/Expected/QuicDeriveSecretX86Entry.lean) | [Canonical memory, clear direction flag and 1,528 bytes below the return slot](../../lean/Expected/QuicDeriveSecretX86Outcome.lean) |
| ARM64 | [x20 holds TLS](../../lean/Expected/QuicDeriveSecretARM64Entry.lean) | [Aligned stack and memory permissions](../../lean/Expected/QuicDeriveSecretARM64Outcome.lean) |
| RISC-V | [s2 holds TLS](../../lean/Expected/QuicDeriveSecretRISCV64Entry.lean) | [Stable ordinary RAM, translations and fetch grants](../../lean/Expected/QuicDeriveSecretRISCV64Outcome.lean) |

The platform establishes the images and permissions for the children
under permitted memory changes. The proofs connect the saved registers,
arguments, memory contents and returns at the two calls. The caller
retains the buffers, excludes competing writes and keeps the output,
digest and stack private through their lifetime. There are no callbacks,
OS operations, pending accesses or failure paths.

[Sample proofs](../../lean/Proofs/QuicDeriveSecretRegistered.lean)
use both handshake destinations, all admitted label lengths and
transcript counts, and distinct secret inputs. They establish buffer
geometry and reference lengths. Loaded machine states and access grants
remain platform and caller obligations.

## Observations

Addresses, stack and return pointers, code placement, label length and
transcript count are public. The paired proof allows the secret, label,
transcript payload, private stack, digest and result bytes to differ.
Only the output end pointer is returned publicly. The two executions
have matching modeled observations through both calls. Every timing
function of those observations agrees under the stated target timing
models. Physical side channels and speculation are outside this claim.
The caller controls preparation, invocation timing and use of results.

## Binding and validation

The [artifact checker](../../tests/verification/check_derive_secret_linked.py)
compares four incoming call windows from handshake and application key
derivation. It checks both nested calls against the registrations for
the same source and runner. RISC-V also binds two bytes of fetch padding.
Lean proves the targets under a common slide. The loader preserves code,
offsets and permissions. LLVM tools, artifact extraction and registration
scripts are trusted for these comparisons.

The [Lean generator](../../tests/verification/QuicDeriveSecretReferenceVectors.lean)
covers all label lengths, four traffic labels, transcript padding
boundaries and full capacity. The [harness](../../tests/verification/quic_derive_secret_vectors.c)
checks the end pointer and all 8,448 arena bytes for 426 records at
16 layouts on each target. Linux executes natively on x86-64 and under
QEMU on ARM64 and RISC-V. The macOS and Windows tests execute portable
linked core slices on Linux and exclude native loader behavior.

# TLS Finished authentication

[`quic_finished_mac`](../reference/tls.md#function-quic_finished_mac)
uses a 32-byte handshake traffic secret and the transcript in the TLS block.
The [Lean reference](../../lean/Reference/QuicFinishedMac.lean)
expands the secret with the eight bytes of `finished`, an empty context
and output length 32. It applies HMAC-SHA256 with that key to the SHA-256
transcript digest.

## Execution and memory

The [postcondition](../../lean/Expected/QuicFinishedMacMemory.lean) specifies
the digest at TLS offset 616 and the MAC at the output pointer, each 32 bytes.
Both use the initial inputs. The ABI requires separate output storage. The proof also
covers overlap with the secret if the output avoids the digest. Every byte outside those two regions and the private
stack is preserved. The proof includes the zero return status, return address,
stack pointer and callee-saved registers.

| Proof | Function bytes | Stack including callees | Wrapper instructions | Digest copy instructions |
| --- | ---: | ---: | ---: | ---: |
| [x86-64](../../lean/Proofs/QuicFinishedMacX86_64Registered.lean) | 261 | 1,824 | 55 | 36 |
| [ARM64](../../lean/Proofs/QuicFinishedMacARM64Registered.lean) | 308 | 1,792 | 65 | 30 |
| [RISC-V](../../lean/Proofs/QuicFinishedMacRISCV64Registered.lean) | 222 | 1,920 | 73 | 37 |

The RISC-V fetch image includes the next two bytes. The
[registered statement](../../lean/Expected/QuicFinishedMacRegistered.lean)
also accounts for expansion, transcript hashing and HMAC. The bounds apply
to transcripts of 0 through 7,440 bytes. The TLS count is the word at offset
720. The transcript starts at offset 728.

## Assumptions and observations

The caller supplies valid stack space, a well-formed TLS buffer, the
linked images and literal, and the memory permissions and alignment each
target requires. RISC-V uses the Linux RAM mapping and Sail execution
conditions, including unique physical addresses for writable bytes and
eight-byte output alignment. ARM64 also requires this alignment. The proofs use the linked
[Expand-Label](quic-expand-label.md), [TLS hash](quic-tls-hash.md),
[copy](quic-copy.md) and [HMAC dependency](../models/hkdf-dependency.md).
The two calls to SHA inside the final HMAC operate on fixed lengths.

The [x86-64](../../lean/Proofs/QuicFinishedMacX86Equal.lean),
[ARM64](../../lean/Proofs/QuicFinishedMacARM64Equal.lean) and
[RISC-V](../../lean/Proofs/QuicFinishedMacRISCV64Equal.lean) proofs
construct a common trace for two executions with the same code placement,
stack, TLS, secret and output addresses, transcript length and return address.
RISC-V also shares the mapping. Secret and transcript bytes may differ.
Any cost function of the recorded observations therefore agrees. This claim
does not model elapsed hardware time or speculative execution.

The input witnesses cover every admitted length with separate and in-place
outputs and distinguish inputs by their secret bytes. They establish input
and buffer geometry. Execution is conditional on the machine entry and
platform assumptions.

## Built code and vectors

The [linked checker](../../tests/verification/check_finished_mac_linked.py)
checks the wrapper bytes, the literal, both callers, four outgoing call
windows and the linked dependency images. The
[reference generator](../../tests/verification/QuicFinishedMacReferenceVectors.lean)
produces 426 cases including SHA padding boundaries and the maximum length.
The [harness](../../tests/verification/quic_finished_mac_vectors.c) compares
the status and all 8,448 arena bytes at 16 layouts, including in-place
output. It also exercises alignments beyond the proof domain.
The [slice runner](../../tests/verification/check_finished_mac_linked_vectors.py)
executes the seven linked core images on Linux, using QEMU for ARM64 and
RISC-V. These checks exclude native Windows and macOS loader behavior.

# TLS synthetic message hash

The [local helper](../reference/tls.md#function-quic_message_hash) implements
RFC 8446 section 4.4.1. The [reference](../../lean/Reference/QuicMessageHash.lean)
uses EthLib SHA-256 on the original count bytes. The result in the transcript
starts with the handshake type 254 and a three-byte big-endian length of 32.
The digest remains at TLS offset 616 as well. The
[effect](../../lean/Expected/QuicMessageHashMemory.lean) fixes all 44 bytes
at offsets 720 through 763 and preserves the rest of the TLS block outside
these two writes. Old unused room can still contain private bytes.

| Proof | Code bytes | Steps before and after the hash | Combined stack |
|---|---:|---:|---:|
| [x86-64](../../lean/Proofs/QuicMessageHashX86_64Registered.lean) | 150 | 9 + 55 | 712 |
| [ARM64](../../lean/Proofs/QuicMessageHashARM64Registered.lean) | 200 | 9 + 53 | 624 |
| [RISC-V](../../lean/Proofs/QuicMessageHashRISCV64Registered.lean) | 178 plus 2 fetch bytes | 16 + 261 | 720 |

The caller supplies the core ABI register state, valid return address,
aligned stack and exclusive, independently sized storage in the
[x86-64](../../lean/Expected/QuicMessageHashX86Entry.lean),
[ARM64](../../lean/Expected/QuicMessageHashARM64Entry.lean) or
[RISC-V](../../lean/Expected/QuicMessageHashRISCV64Entry.lean) entry.
The loader and environment supply instruction support, ordinary memory
and the listed translation and permission grants. RISC-V uses the same
address placement for the two executions. The caller establishes the
ByteList layout. The helper accepts every payload of the declared length.
It makes no OS calls, retains no resources and has no failure return.

Each proof constructs the nested [TLS hash](quic-tls-hash.md) invocation,
including its fetched SHA execution. The source and destination differ by
116 bytes. The [alignment lemma](../../lean/Proofs/QuicMessageHashAlignment.lean)
rules out simultaneous eight-byte alignment. The linked call to `quic_copy`
is unreachable. The x86-64 path uses 32 forward byte iterations of `rep movsb`.
ARM64 transfers four words and RISC-V executes a 32-byte loop. The enclosing proof checks the length update, frame and return
through the linked instructions. The full instruction bound is 610,000.

The paired theorem fixes the linked profile, addresses, stack and return
locations and original byte count. Payload bytes, prior digest and scratch
can differ. Both runs have the same instruction and data access observations,
including the nested hash trace, so every cost function of that trace agrees.
Hardware cycles, speculation and caller-controlled scheduling or disclosure
are outside the observation model.

The [registration](../../lean/Expected/QuicMessageHashRegistered.lean)
checks simultaneous address placement and room for every admitted length
with distinct inputs at positive lengths. These witnesses cover data and
geometry only. Full OS machine initialization is an environment assumption.
The [binary check](../../tests/verification/check_message_hash_linked.py)
binds both calls in `quic_tls_message`, both outgoing sites and the child
records for the same artifact and revision. It checks placement and code
identity separately from the trust placed in the calling context.

The [vectors](../../tests/verification/QuicMessageHashReferenceVectors.lean)
cover 213 lengths with two seeds. The [linked test](../../tests/verification/check_message_hash_linked_vectors.py)
compares all 8,240 arena bytes twice per vector, varying alignment and prior
memory. Linux native and QEMU execution uses core code from three Linux,
two macOS and two Windows runners. This test excludes native OS loader behavior.

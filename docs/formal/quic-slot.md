# `quic_slot` linked development checks

The [Lean reference](../../lean/Reference/QuicSlot.lean) follows the pinned
asm-quic `0a93349` [handle requirements](../reference/node.md#function-quic_slot),
[internal state layout](../../include/state.inc) and `quic_layout`. The
connection and stream tables are internal to asm-quic. [ETHLIB at
`c8ebfeda`](https://github.com/ethereum/EthLib/tree/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic)
covers the wire, packet, protection and TLS operations.

The leaf receives four aligned u64 input words, an explicit read-only state
buffer and an exclusive aligned u64 output word. It returns status zero.
An eligible index is below the table count. Each such index identifies a full
aligned slot inside the caller's independently established state extent.
The generation comes from the first four bytes of the slot. A matching
generation permits the read of the four-byte in-use word. The leaf writes the
relative offset for a live match and zero in the other cases.

## Linked evidence

The [binding checker](../../tests/verification/check_slot_linked.py) verifies
the leaf and both complete caller spans against the Lean registration for all
seven development runners. It checks each artifact digest, native format,
ISA, instruction boundaries, incoming edge roster, and executable mappings
and relocations covering the leaf and wrappers. `quic_conn` and `quic_stream`
supply the table metadata and convert the returned offset into their existing
pointer result. The [caller proof](../../lean/Proofs/QuicSlotCall.lean) checks
the setup operands, branch displacement and conditional continuation.
Given the output word, the continuation loads it, leaves zero as zero and
adds the state base to a nonzero offset.

The assembly revision is `b1163d0f0a660cfd858aed7ba4b3ec0ce0f91981`.
The artifact manifest SHA-256 is
`679fc48b795537be1dad601ea6686f88a447edfd84f14b683cf53c77b9b39504`.
The binding report SHA-256 is
`20467d79c5431d6cae6e96df758e8d0a72faeb411cd9fe5b535ce71e19fc1535`.
Integrated runner and loop tests passed on Linux x86-64, Linux ARM64,
Linux RV64GC and macOS ARM64. The Linux ARM64 and RV64GC runs used QEMU user
mode.

## Scoped Lean evidence

| Scope | Statement | Proof |
|---|---|---|
| All profiles | [In-bounds candidate arithmetic](../../lean/Expected/QuicSlotArithmetic.lean), [caller roster and continuation](../../lean/Expected/QuicSlotCall.lean) | [Addressing](../../lean/Proofs/QuicSlotArithmetic.lean), [callers](../../lean/Proofs/QuicSlotCall.lean) |
| x86-64 | [Decoded instruction boundaries and initial bounds branch](../../lean/Expected/QuicSlotX86.lean) | [Proof](../../lean/Proofs/QuicSlotX86.lean) |
| ARM64 | [Instruction decoding and initial bounds branch](../../lean/Expected/QuicSlotARM64.lean), [candidate arithmetic, generation, occupancy and return stages](../../lean/Expected/QuicSlotARM64Stages.lean) | [Decoding and bounds](../../lean/Proofs/QuicSlotARM64.lean), [stages](../../lean/Proofs/QuicSlotARM64Stages.lean) |
| RV64GC | [Instruction decoding under the pinned Sail feature model](../../lean/Expected/QuicSlotRV.lean) | [Proof](../../lean/Proofs/QuicSlotRV.lean) |

The independently built Expected and Reference archive uses revision
`fbff4bb` and SHA-256
`7f507cc48eb01e50140555e503184012fa45ac26d395f571fdc0e9e1d02c6cfb`.
Lean 4.29.1 recompiled the candidate proofs from revision `a604115` and
checked their exact types against those expected statements. The axiom audit
reported only `propext`, `Quot.sound` and `Classical.choice`.

| Fresh kernel replay | Log SHA-256 |
|---|---|
| x86-64 | `41190fb7e491963d84e7e0bebe6ba92e2ecef3099c8c580c408216206ff98168` |
| ARM64 | `918ae1ec4e54185f2e55dcec06958a08267094a350cf66c7526a416a9f6816fa` |
| RV64GC | `091cc9616d98080d82a0592eadb55a1cf08c30f77a997696088c011dc926c1ec` |

The [ARM64 fetched execution](../../lean/Proofs/QuicSlotARM64Run.lean) starts
from the measured loaded image and uses the pinned decoder and semantics on
each of the four reachable paths. The complete-run theorem establishes
existence and uniqueness for the expected retirement count. It checks exact
retired PCs and effective addresses and widths, status zero, return PC, SP
and preserved GPRs. The [integration proof](../../lean/Proofs/QuicSlotARM64Integration.lean)
checks the byte frame, projected state reads and the measured caller
continuations against the executed result.

The [x86-64 fetched execution](../../lean/Proofs/QuicSlotX86Run.lean) also
covers all four paths. It checks the retired PCs, access addresses and widths,
reference output, status zero and preserved registers. The proof includes
unchanged code bytes and the return address on the stack. The
[x86-64 integration proof](../../lean/Proofs/QuicSlotX86Integration.lean)
checks the byte frame, projected reads and both measured caller continuations.

The [RV64GC fetch proof](../../lean/Proofs/QuicSlotRVFetch.lean) checks all
19 mapped instruction sites against the pinned Sail decoder, compressed
instruction expansion and the retirement interface.
These additions have the following fresh Lean 4.29.1 replay logs. The exact
statement and axiom audit used split Expected and candidate source trees.

| Scope | Expected revision | Candidate revision | Log SHA-256 |
|---|---|---|---|
| ARM64 fetched run and integration | `59cdfa9` | `a6f977b` | `b8efe87ada9338f074eaaa0ec33a72f8d1a78205817b3af2fc27ce693bb7a977` |
| x86-64 fetched run and integration | `2d97b5a` | `c4bcacf` | `3739e8367de178407f25318ef3196113396cca02058185cfe1aeb1538070586b` |
| RV64GC mapped fetch, decode and retirement | `2d97b5a` | `c4bcacf` | `79a1e352b5ecac9b0410033e860bde7b9fad896ce52359803328e62fa82e1311` |

Separate `leanchecker --fresh` replays used copies of the candidate
objects with the isolated Expected objects and pinned dependencies.

| Candidate module | Log SHA-256 |
|---|---|
| `Proofs.QuicSlotARM64Integration` | `4d95ba10bd0bd2c69e20521436df93e79c880293f288ec75f8e6cea42517222d` |
| `Proofs.QuicSlotX86Integration` | `734946670362ad2e3362b3f460a94e2a9173f16ee676c6babb959843138b11fc` |
| `Proofs.QuicSlotRVFetch` | `fe7abbc76d395628dc899a5f98b7adec697600973f9f0db73f6b80b5da3e6b3b` |

The RV64GC full fetched execution and the seven profile-specific
baseline `equal` proofs are open.

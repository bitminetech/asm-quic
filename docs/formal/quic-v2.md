# quic_v2 pair decoding

The core ABI takes an aligned wire buffer, an independently established byte
extent and an exclusive 24-byte output. It returns status 2 for a truncated
first or second encoding and preserves that output. On success it publishes
the two values and their combined width. [Function contract](../reference/packets.md#function-quic_v2)

## Portable reference

The [reference](../../lean/Reference/QuicV2.lean) composes two single-varint
decodes at ETHLIB commit `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. It accepts
1-, 2-, 4- and 8-byte encodings, including non-minimal widths. The staging
proof shows that copying up to eight bytes at the second cursor preserves
the pair result, and that a caller's sixteen-byte prefix preserves it as
well. It also proves publication rollback as a relation on the output
fields and bounds successful consumption by the original available input.
[Expected statements](../../lean/Expected/QuicV2Reference.lean)
[Proofs](../../lean/Proofs/QuicV2Reference.lean)

## Entry and runtime premises

The [registered contract](../../lean/Expected/QuicV2Baseline.lean) quantifies
over placements at a registered incoming edge. The caller supplies aligned
arguments, a readable count, the indicated wire extent, a representable
one-past address and an exclusive result area. The writable frame and
output must be disjoint from each other, the inputs and executable bytes.
The caller maintains ordinary mapped memory and excludes conflicting access
until return. The RV64 Linux instance requires stable translation and
ordinary RAM grants for the stated accesses, including instruction fetches,
the backing for both scratch words and the final fetch halfword.

The public key records addresses, the available length and each reached
width selector. It determines the sequence of instruction addresses and
data accesses, including nested calls. The cost claim is relative to the
registered event costs. The caller remains responsible for protecting
payloads, scratch and decoded values.

## Checked executions

| Targets | Expected statements | Proofs | Trace bound |
|---|---|---|---|
| Linux, macOS and Windows x86-64 | [Expected](../../lean/Expected/QuicV2X86_64Baseline.lean) | [Equal](../../lean/Proofs/QuicV2X86_64Equal.lean) | 272 |
| Linux, macOS and Windows ARM64 | [Expected](../../lean/Expected/QuicV2ARM64Baseline.lean) | [Equal](../../lean/Proofs/QuicV2ARM64Equal.lean) | 240 |
| Linux RV64GC | [Expected](../../lean/Expected/QuicV2RISCV64Baseline.lean) | [Equal](../../lean/Proofs/QuicV2RISCV64Equal.lean) | 288 |

The execution follows the fetched caller and each reached decoder through
the first return to the incoming continuation. The second decode uses
the staged suffix and the count produced by the caller. A failure of
either decode preserves every output byte. Success writes the first value,
second value and total consumed length in that order.

The [registered edges](../../lean/Expected/QuicV2Linked.lean) cover four
calls from `quic_frames` and one each from `quic_v3`, `quic_frame_ack` and
`quic_frame_new_cid`. The [linked verifier](../../tests/verification/check_nested_calls.py)
checks all seven setups, direct calls and continuations, the two outgoing
calls and the matching `quic_vget` proof record in the same artifact.
The RV64 image has 186 bytes plus the checked two-byte fetch tail.

The [Linux harness](../../tests/runner/v2_image_vectors.c) exercises
104,449 cases per ISA using the linked pair and decoder bytes at their
original relative displacement. It checks the count, status, result words,
adjacent sentinels and rollback.

# Stream range insertion verification

The [stream range insertion contract](../reference/streams.md#function-quic_ranges_add)
loans a fixed-capacity list and a separate 24-byte request. The request holds
start, end and capacity as little-endian u64 words. Capacity four covers
lost and CRYPTO receive ranges. Capacity six covers acknowledged stream
ranges. The count uses the first of eight header bytes.

The independently sealed [byte reference](../../lean/Reference/QuicRangesAdd.lean)
uses the pinned ETHLIB little-endian codec. Insertion coalesces touching
intervals. A full loss list covers the intervening gap through its last
range and coalesces the covered suffix. A full ACK list returns
`QUIC_BUFFER_TOO_SMALL` for a separate range, preserving every list byte.
The existing CRYPTO receive guard ensures a full list only accepts a range
that touches an active interval.

The ACK overflow policy entered assembly in
`90770d82c7c76786e1c017d1b57f45cdb8d96239`. On exact overflow the ACK
caller first handles contiguous progress. If seven disjoint ranges
remain, the caller keeps the six earliest and schedules the omitted
interval through `quic_stream_lost`. A retry for an incoming earlier range
passes the same two buffer pointers after dropping the previous latest
slot. The [independent ACK policy](../../lean/Reference/QuicStreamAcknowledged.lean)
was sealed from `91823f029924e1bbf0b713f78b4640b7dbb7dc3c`.
The archive `trusted/stream-ack-policy-91823f0/source.tar` has SHA-256
`e37308b28171b4e7c28befc60bdb38d3c20b0b10bd307363447d659f2f73ceb7`.

## Linked images and expected statements

| Profile | Expected equality proposition | Linked leaf bytes |
| --- | --- | ---: |
| Linux, Windows and macOS ARM64 | [ARM64](../../lean/Expected/QuicRangesAddARM64.lean) | 368 |
| Linux, Windows and macOS x86-64 | [x86-64](../../lean/Expected/QuicRangesAddX86_64.lean) | 298 |
| Linux RISC-V | [RISC-V](../../lean/Expected/QuicRangesAddRISCV64.lean) | 246, plus two bytes of fetch padding |

[The registered checker](../../tests/verification/check_transport_leaves.py)
compares each image and its instruction boundaries with the linked runner.
It checks all four [direct calls](../../lean/Expected/QuicRangesAddImages.lean)
and their continuations, including both calls from `quic_stream_acked`.
The RV64 image includes the two bytes fetched beyond the last compressed
return. Those bytes do not supply another retirement site.

The earlier independently extracted runner manifest
`trusted/artifacts-8550794/runners.json` has SHA-256
`383c3a5e5caebaca6130708cc70b5c12f6f620f7d42bb6b764fc0fa77a63d3cb`.
The linked receipt `integration/quic-ranges-add-linked-8550794.json`
has SHA-256
`4ab8b6d051d8c354cf64b1baa70ce88a327910ee3128e95baeced41fe7294d93`.
It covers all seven leaf images, the four direct calls from three functions per profile and
the absence of callees.

## Checked development results

- [Reference bounds and frames](../../lean/Proofs/QuicRangesAddReference.lean) prove rollback, bounds for the selected splice, preservation of the seven metadata bytes and the exterior memory frame.
- [Reference interval order](../../lean/Proofs/QuicRangesAddOrder.lean) proves that successful exact and widened-loss splices preserve the logical interval ordering.
- [ARM64 byte projections](../../lean/Proofs/QuicRangesAddARM64Bytes.lean) and [x86-64 byte projections](../../lean/Proofs/QuicRangesAddX86Bytes.lean) identify the reference request, count and active entries with machine reads for in-bounds bytes.
- [ARM64 fetched execution lemmas](../../lean/Proofs/QuicRangesAddARM64Fetch.lean) cover executable decoding, all three return blocks, the complete unsupported-capacity rejection path, entry validation for legal requests, and induction over the prefix of strictly earlier intervals. They also cover the unsigned candidate overlap test and the memory-preserving rejection when a full ACK list cannot accept a disjoint interval. The success epilogue ties three fetched stores to a byte-level update inside a writable list region disjoint from code.
- The [registered ARM64 append proof](../../lean/Proofs/QuicRangesAddARM64Append.lean) proves that requests with room and all existing ranges strictly earlier run from entry to the registered continuation, satisfy the ABI, and match the reference status and byte memory. The [registered invalid-request proof](../../lean/Proofs/QuicRangesAddARM64Invalid.lean) and [registered full-ACK proof](../../lean/Proofs/QuicRangesAddARM64FullAck.lean) cover status 2 for invalid requests and status 1 for a disjoint insertion into a full ACK list, respectively. Both preserve all input memory. Lean 4.29.1 checked these three results at trust level zero.
- [x86-64 fetched execution lemmas](../../lean/Proofs/QuicRangesAddX86Fetch.lean) cover all return blocks, request validation, the initial scan and candidate selection, the append fast path and success stores. The [registered invalid-request proof](../../lean/Proofs/QuicRangesAddX86Invalid.lean) and [registered full-ACK proof](../../lean/Proofs/QuicRangesAddX86FullAck.lean) match reference status and memory, including byte-for-byte rollback and ABI preservation.
- [RISC-V fetched execution lemmas](../../lean/Proofs/QuicRangesAddRISCV64Fetch.lean) cover deterministic Sail retirement, instruction-fetch extent, and retirement of all compressed status writes and returns.
- [ARM64 end-to-end equality](../../lean/Proofs/QuicRangesAddARM64Public.lean) proves the Linux, Windows and macOS registrations over actual fetched execution. The proofs cover exact output bytes, ABI preservation and termination, per-loan trace safety and paired observation equality.

- [x86-64 end-to-end equality](../../lean/Proofs/QuicRangesAddX86Equal.lean) proves the Linux, Windows and macOS registrations over actual fetched execution. It relates the fetched instruction sequence and each data address to the public request, count and active ranges.
- [RV64 end-to-end equality](../../lean/Proofs/QuicRangesAddRISCV64Equal.lean) connects the fetched Sail execution to the same reference. The [trace bounds](../../lean/Proofs/QuicRangesAddRISCV64TraceSafety.lean) cover all branches in 256 instructions and the [paired proof](../../lean/Proofs/QuicRangesAddRISCV64Public.lean) compares active rows only after validating capacity and count.

## Earlier development evidence

[Development replay](../../tests/verification/check_ranges_add_development.sh)
rebuilds the independently sealed expected definitions from
`c71819d52317b065ffc9f95ba7069681bd56e35e` using Lean 4.29.1. It checks
the linked leaf bytes and recorded caller edges. It checks the six ARM64 and x86-64 theorem types against the sealed statements with
`CheckScoped`. It audits theorem axioms and rechecks the expected definitions
and candidate proofs with `leanchecker --fresh`.

The replay logs under `quic-ranges-add-agent` on the verification host
record the exact-identity and kernel checks. The RISC-V entry records an earlier replay of the fetched return blocks.

| ISA | Log | SHA-256 |
| --- | --- | --- |
| ARM64 | `replay-arm64-equal-98a842c.log` | `63a0e8d237daa85e0dc767d39d9eca7fca30e47c057851a36337ebda51c59db6` |
| x86-64 | `replay-x86-equal-37327436.log` | `1dfcba587da2a575b962dd06a52001cb9e6209d1f946b1e370cb029f4b265948` |
| RISC-V | `replay-production-riscv64.log` | `49626032ccbde356ad6bf3c24a8d9c1a9de12653513f15736ae13fa0eb8cbb86` |

## Focused vectors

The leaf passed 135,339 focused cases on each of Linux
ARM64, Linux x86-64, Linux RISC-V and native macOS ARM64. The
[C runner](../../tests/runner/ranges_add.c) compares status, all list
words, the full request and surrounding canaries to a stable-deletion
oracle. It covers both supported capacities, invalid capacities,
oversized count bytes, reversed endpoints, unsigned high-bit endpoints,
append, insertion, overlap, adjacency, coalescing, loss fallback and
ACK capacity rejection. The [Lean vector oracle](../../tests/runner/lean/QuicRangesAddVectors.lean)
matched status and all 160 fixture bytes for the same cases.

The [caller fixture](../../tests/runner/stream_ack_ranges.c) passed 37
calls on each of the same four profiles in the combined production build
`8550794ba2cf89e2593d76b11dd50634028e5756`. It covers all seven exact
insertion positions, both kinds of omitted range, FIN metadata,
contiguous advancement, unsigned high-bit offsets and loss-only gap filling.

The exact host-side fixtures and invocation scripts are in
`quic-ranges-add-agent/focused-8550794` and
`quic-stream-acked-agent/focused-8550794`. The combined caller
fixture adds a freestanding non-Apple `memset` and an Apple `main`
to the tracked fixture. Its SHA-256 is
`1913a6c7b1020fd6430c3b08ca1d15e3b90d5fd0e4d1fabb703985e198771241`.

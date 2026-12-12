# Stream range insertion development evidence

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

The provisional assembly revision is
`b994aa418622e374b19b023ec3ebfcf1a9971674`. The helpers are leaves.
`quic_stream_acked`, `quic_stream_lost` and `quic_on_crypto` each pass
two buffer pointers using the core ABI. The ACK caller's policy for
remembering ranges after capacity rejection remains pending. This revision
is development evidence for the leaf.

## Linked images and expected statements

| Profile | Expected equality proposition | Linked leaf bytes |
| --- | --- | ---: |
| Linux, Windows and macOS ARM64 | [ARM64](../../lean/Expected/QuicRangesAddARM64.lean) | 368 |
| Linux, Windows and macOS x86-64 | [x86-64](../../lean/Expected/QuicRangesAddX86_64.lean) | 298 |
| Linux RISC-V | [RISC-V](../../lean/Expected/QuicRangesAddRISCV64.lean) | 246, plus two bytes of fetch padding |

The independently extracted runner manifest
`trusted/artifacts-b994aa4/runners.json` has SHA-256
`aede2e6bae5c58c98c66a45e3b51fd02a5a7ff11e4fbef8e17fc3e5a1a17cc44`.
The linked receipt `integration/quic-ranges-add-linked-b994aa4.json`
has SHA-256
`4a6412a2f983ea688c824a4c5e8b9baf74a64235512653665a0b67c7541f7e45`.
It covers all seven leaf images, the three callers per profile and the
absence of callees.

## Checked development results

- [Reference bounds and frames](../../lean/Proofs/QuicRangesAddReference.lean) prove rollback, bounds for the selected splice, preservation of the seven metadata bytes and the exterior memory frame.
- [Reference interval order](../../lean/Proofs/QuicRangesAddOrder.lean) proves that successful exact and widened-loss splices preserve the logical interval ordering.
- [ARM64 byte projections](../../lean/Proofs/QuicRangesAddARM64Bytes.lean) and [x86-64 byte projections](../../lean/Proofs/QuicRangesAddX86Bytes.lean) identify the reference request, count and active entries with machine reads for in-bounds bytes.
- [ARM64 fetched execution lemmas](../../lean/Proofs/QuicRangesAddARM64Fetch.lean) cover executable decoding, all three return blocks the complete unsupported-capacity rejection path and each prefix scan branch induction over a prefix of strictly earlier intervals the unsigned candidate overlap test and memory-preserving rejection when the disjoint ACK list is full. The success epilogue ties three fetched stores to a byte-level update inside a writable list region disjoint from code.
- [x86-64 fetched execution lemmas](../../lean/Proofs/QuicRangesAddX86Fetch.lean) cover executable decoding and retirement of the three returns, both status-return blocks and the complete unsupported-capacity rejection path, including the continuation read.
- [RISC-V fetched execution lemmas](../../lean/Proofs/QuicRangesAddRISCV64Fetch.lean) cover deterministic Sail retirement, instruction-fetch extent, linked status and return decoding, and retirement of every compressed return.
- The seven end-to-end equality theorems remain open.

[Development replay](../../tests/verification/check_ranges_add_development.sh)
rebuilds the independently sealed expected definitions from
`c67cf611c53f42366a36b78cec6a19a2cb5057a8` using Lean 4.29.1. It checks
the linked leaf bytes and recorded caller edges, audits the partial
theorem axioms and rechecks these lemmas with `leanchecker --fresh`.

The replay logs under `quic-ranges-add-agent` on the verification host
record the exact-identity and kernel checks.

| ISA | Log | SHA-256 |
| --- | --- | --- |
| ARM64 | `development-final-stores-arm64.log` | `08bf925c36de5a9e02ee64aaf369abb3f17c82e94f6ecf1b4efe8eaa29591886` |
| x86-64 | `development-byte-refinement-x86_64.log` | `5993121e40e415b38794db5a5a4daf73c0269af42ba8cbd3852c72d72d7a8828` |
| RISC-V | `development-return-riscv64.log` | `1e5b201fd4e31ed48045611fcd97139d0c603d39a3014bc280d86919a6b26e12` |

## Focused vectors

The provisional leaf passed 135,339 focused cases on each of Linux
ARM64, Linux x86-64, Linux RISC-V and native macOS ARM64. The
[C runner](../../tests/runner/ranges_add.c) compares status, all list
words, the full request and surrounding canaries to a stable-deletion
oracle. It covers both supported capacities, invalid capacities,
oversized count bytes, reversed endpoints, unsigned high-bit endpoints,
append, insertion, overlap, adjacency, coalescing, loss fallback and
ACK capacity rejection. The [Lean vector oracle](../../tests/runner/lean/QuicRangesAddVectors.lean)
matched status and all 160 fixture bytes for the same cases.

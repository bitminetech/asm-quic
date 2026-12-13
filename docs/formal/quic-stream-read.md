# Stream queue read proof development

The local reference validates the retained send interval and concatenates the payloads of its linked chunks before taking the requested slice. The reference checks the RFC 9000 STREAM span limit and proves that each nonempty successful slice satisfies the pinned ETHLIB frame validity predicate. [Function contract](../reference/packets.md#function-quic_stream_read) · [Lean reference](../../lean/Reference/QuicStreamRead.lean) · [Reference properties](../../lean/Proofs/QuicStreamReadReference.lean)

The common traversal proof gives a decreasing retained-byte budget and derives the same source offsets as slicing the concatenated chunks. It bounds every read by the independent arena extent and every write by the requested count, including the provisional prefix on a malformed queue. ARM64 proofs cover instruction decoding, fetched capacity and queue setup checks, chunk-header checks, chunk selection, the byte-copy segment and return tails. The ARM64 entry-to-return proof covers all loaded calls, including multi-chunk copies, short destinations, malformed metadata and empty requests. It establishes agreement with the reference status and successful output, the ABI, and the memory frame. The full `Baseline.Equal` theorem for each ARM64 profile also establishes safe accesses, the instruction bound, and equality of control and address observations for paired calls with protected metadata. The x86-64 proofs establish exact instruction fetch, the capacity and setup paths, all chunk-header and chunk-selection branches, contiguous byte copying within a checked chunk, and the three status returns. The x86-64 entry-to-return and RV64 ISA execution proofs remain open. [ARM64 equal proofs](../../lean/Proofs/QuicStreamReadARM64Equal.lean) [Traversal](../../lean/Proofs/QuicStreamReadTraversal.lean) · [ARM64 fetch](../../lean/Proofs/QuicStreamReadARM64Fetch.lean) · [ARM64 copy](../../lean/Proofs/QuicStreamReadARM64Copy.lean)

## Evidence

| Input | Identity |
|---|---|
| Source of all seven linked images | asm-quic commit `0a73adfd337bf3c39e771a0feb99c6a83527e42d` |
| Frozen reference | asm-quic commit `39efc8ca5a39faa9f75a07925cd58084a252d710` |
| Independent Expected source closure | `trusted/stream-read-expected-a675a9f/source.tar`, SHA-256 `d9c6f9ae43f1a067d5243280f75bd86b4cac82d7c74deaabf34b3cbd4829086e` |
| ETHLIB Frame and dependency overlay | `trusted/assign-ids-ethlib-c8ebfed/source.tar`, SHA-256 `e6f0224156e6f9f189655b6baca9b71db58e4f9bd7d97e93ffa27c9a83252629` |
| Linked extraction and branch audit | `integration/quic-stream-read-linked-0a73adf.json`, SHA-256 `38266e9897f17b3fe74caea4255ef813aba4b9369550ac5be0f40790cd68a70e` |
| Linked artifacts manifest | `trusted/artifacts-0a73adf/runners.json`, SHA-256 `a3f6b3a70112615ef704943ea25e799dd2731b5849ad2ba2478b2a1f49ff42e0` |

The linked audit records one direct edge from `quic_stream_frame` and no outgoing edge on each target. The body comparison checks all three OS images for each of ARM64 and x86-64 and the RV64 Linux image with its separate fetch padding. The focused runtime test reported 40,420 passing cases per isolated linked body. Cases include non-monotonic multi-chunk links, short destinations, malformed chunk metadata, cyclic links and empty ranges. [Lean reference vectors](../../tests/verification/QuicStreamReadReferenceVectors.lean)

Replay uses Lean 4.29.1 and the pinned Put24 target ISA model installations. The replay script rebuilds the sealed source closure, checks that its outputs remain intact while building the candidate components, replays the proofs with a fresh kernel, checks each ARM64 theorem against the sealed statement and axiom allowlist, and compares the Lean images with the independently extracted bytes. The extraction tools, loader mapping and ordinary RAM permissions remain in the trust boundary. [Component replay](../../tests/verification/replay_stream_read_components.sh)

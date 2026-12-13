# Stream queue read proof development

The local reference validates the retained send interval and concatenates the payloads of its linked chunks before taking the requested slice. The reference checks the RFC 9000 STREAM span limit and proves that each nonempty successful slice satisfies the pinned ETHLIB frame validity predicate. [Function contract](../reference/packets.md#function-quic_stream_read) · [Lean reference](../../lean/Reference/QuicStreamRead.lean) · [Reference properties](../../lean/Proofs/QuicStreamReadReference.lean)

All seven entry-to-return `Baseline.Equal` theorems cover the reference status and successful output, ABI and memory preservation, safe accesses, the execution bound, and equality of public control and address observations. The common traversal proof decreases the retained-byte budget at every valid chunk and derives the copied offsets from the logical queue slice. The machine proofs include multi-chunk reads, short destinations, malformed metadata, and empty requests. They protect reachable in-bounds metadata even when a later check rejects the queue. The caller discards any provisional destination prefix after failure. [ARM64 theorems](../../lean/Proofs/QuicStreamReadARM64Equal.lean) · [x86-64 theorems](../../lean/Proofs/QuicStreamReadX86Equal.lean) · [RV64 Linux theorem](../../lean/Proofs/QuicStreamReadRVEqual.lean) · [Common traversal](../../lean/Proofs/QuicStreamReadTraversal.lean)

## Evidence

| Input | Identity |
|---|---|
| Source of all seven linked images | asm-quic commit `0a73adfd337bf3c39e771a0feb99c6a83527e42d` |
| Frozen reference | asm-quic commit `39efc8ca5a39faa9f75a07925cd58084a252d710`, `trusted/stream-read-reference-39efc8c/source.tar`, SHA-256 `a3ec4b06e3703929ecfe73d05345194e314c5e744200d4e0f816e5c848e1b692` |
| Independent Expected source closure | `trusted/stream-read-expected-a675a9f/source.tar`, SHA-256 `d9c6f9ae43f1a067d5243280f75bd86b4cac82d7c74deaabf34b3cbd4829086e` |
| ETHLIB Frame and dependency overlay | `trusted/assign-ids-ethlib-c8ebfed/source.tar`, SHA-256 `e6f0224156e6f9f189655b6baca9b71db58e4f9bd7d97e93ffa27c9a83252629` |
| Linked extraction and branch audit | `integration/quic-stream-read-linked-0a73adf.json`, SHA-256 `38266e9897f17b3fe74caea4255ef813aba4b9369550ac5be0f40790cd68a70e` |
| Linked artifacts manifest | `trusted/artifacts-0a73adf/runners.json`, SHA-256 `a3f6b3a70112615ef704943ea25e799dd2731b5849ad2ba2478b2a1f49ff42e0` |
| Focused linked-body runtime results | `integration/focused-images-0a73adf/quic_stream_read.log`, SHA-256 `e08c30c8e5f326fe0a9d08257a00b1c251e548a0aa68d18994fed050baba0003` |
| Successful seven-profile fresh replay | Proof commit `b1430c64c585f22a0131adfc9b4e3821f01a915f`, `quic-stream-read-agent/replay-b1430c64.log`, SHA-256 `e08d7474776a1f35af1c41574c9235d5e6ef872bd4a870f122af035dad387ca1` |

The linked audit records one direct edge from `quic_stream_frame` and no outgoing edge on each target. The body comparison checks all three OS images for each of ARM64 and x86-64 and the RV64 Linux image with its separate fetch padding. The focused runtime test reported 40,420 passing cases per isolated linked body. Cases include non-monotonic multi-chunk links, short destinations, malformed chunk metadata, cyclic links and empty ranges. [Lean reference vectors](../../tests/verification/QuicStreamReadReferenceVectors.lean)

Replay uses Lean 4.29.1 and the pinned Put24 target ISA model installations. The replay script rebuilds the sealed source closure, checks that its outputs remain intact while building the candidate components, replays the proofs with a fresh kernel, checks all seven theorems against the sealed statement and axiom allowlist, and compares the Lean images with the independently extracted bytes. The extraction tools, loader mapping and ordinary RAM permissions remain in the trust boundary. [Component replay](../../tests/verification/replay_stream_read_components.sh)

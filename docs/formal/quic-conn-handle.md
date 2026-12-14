# `quic_conn_handle` linked development proof

The [reference](../../lean/Reference/QuicConnHandle.lean) derives the
connection index from the 2520-byte stride and packs it with the full
32-bit slot generation. The reference uses the QUIC layout documented in
[node.md](../reference/node.md) and defined in `include/state.inc` at
asm-quic `be52e89ddbca6ddc014c84b8bf67376445a387a2`. The
[ETHLIB QUIC modules](https://github.com/ethereum/EthLib/tree/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic)
cover the wire protocol. The slot layout belongs to asm-quic.

| ISA | Profiles | Expected | Proof |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [Statement](../../lean/Expected/QuicConnHandleX86.lean) | [Equality proofs](../../lean/Proofs/QuicConnHandleX86.lean) |
| ARM64 | Linux, Windows, macOS | [Statement](../../lean/Expected/QuicConnHandleARM64.lean) | [Equality proofs](../../lean/Proofs/QuicConnHandleARM64.lean) |
| RV64GC | Linux | [Statement](../../lean/Expected/QuicConnHandleRV.lean) | [Equality proof](../../lean/Proofs/QuicConnHandleRV.lean) |

The leaf takes explicit pointers to the state, connection slot and output.
It reads the table offset at state byte 912 and the four generation bytes
at the slot address. It writes the output word and returns status 0.
x86-64 also reads the stack return word. The trace records the retired
instructions and their read and write addresses and widths. The timing
clause uses the model's costs for those public observations.

The calling environment establishes one valid connection-slot position,
readable state and generation, a writable output word disjoint from state,
code and the x86-64 return word, and the core ABI's return and stack
conditions. The loader binds the proof to the registered executable bytes.
ELF uses the linked addresses. PE and Mach-O allow a common page-aligned
slide. The pinned Sail RV64GC configuration uses ordinary RAM. Its output
physical word is separate from the protected mappings of inputs, code and
translation structures. The leaf executes synchronously under the
caller's serialization rule.

The linked report binds the three call sites, their register argument
setup, and their continuations. CONNECTED and CLOSED write into action
byte 16. STREAM_OPENED writes into action byte 24. The Lean execution
starts at the helper entry under the specified caller conditions.

## Historical development evidence

- Assembly and immediate callers at `073d0bb588fc12df066412e5b9fbc96f4fd651a1`.
- Seven-runner manifest SHA-256
  `090cf03da3d7e63d137e46d5c8cfc4b8b8207af7ec8017d3067c1cdc6a85a5cf`.
- Linked binding report SHA-256
  `976a6caa5ce85a59518cb6e4c28798883356a210edb543487c4c6d549f76ac16`.
- Independent reference archive at `e4ab7e3ff7b22fd47374f7efef4329f30c79666c`,
  SHA-256 `4b02d61a051255a41a202f568f25bd8130f86295862d7499ede6ed39b44ed3fc`.
- Candidate-free statement archive at `f3f227a77e1aada76e8de166d327127303e3e98a`,
  SHA-256 `0ee9e0c2ed47ed58ee04b6f36aab24d00dc7f117b49a08f37dc9406ff2951374`.

The [focused runner](../../tests/verification/quic_conn_handle_vectors.c)
exercised all 65,535 legal connection indices and five generations per
index, including zero and `UINT32_MAX`. All 327,675 cases and the full
runner suites passed on Linux x86-64, Linux ARM64, Linux RV64GC and native
macOS ARM64. The Linux test harness exposed the local symbol in a
temporary copy of the core object and checked that its text bytes matched
the original object. The C fixture SHA-256 is
`225de3f343366990e653204710f801069332b18fe6eb990147650d46b10f9a59`.

## Independent replay

Lean 4.29.1 rebuilt the frozen expected statements before loading the
candidate proofs at `b87fec31413207d8a5cb33cb0739828454d4b14d`. The
statement checker verified the declaration providers and compared each
of the seven theorem types with its independent expected type by
definitional equality. Each transitive axiom audit returned
`propext`, `Quot.sound` and `Classical.choice`. Fresh kernel replay
passed for all three architecture modules.

The replay artifacts are under `quic_conn_handle/` on the development
server.

| Artifact | SHA-256 |
|---|---|
| `candidate-b87fec3.tar` | `b91fe598fd9662c9d107150522b3e5030856094260b7101e3c404210a191958b` |
| `replay-b87fec3.sh` | `e36d1d5ae4411a4811d6b01a36e8e46f79579c430ab0ebad0331611e70bad449` |
| `replay-b87fec3-ARM64.log` | `af18c2e760e8f92e84f2ba4def1a823f9625a681e6ae25976dcd4d25597d974e` |
| `replay-b87fec3-X86.log` | `cd04bb92ff404d06e871a8607e824c1f4cad53dd7b48d181fa4a33f5a96d8c0b` |
| `replay-b87fec3-RV.log` | `de8e7c505b80bc3740893fa6a3a931aba0c59e4da683008d31e95a024d1d0950` |

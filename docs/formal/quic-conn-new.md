# QUIC connection creation verification

[Connection creation requirements](../reference/connections.md#function-quic_conn_new)
define the explicit state and role arguments, the state-relative result, and
the connection-limit outcome. The sent-ring trailer supplies the packet history
used by persistent congestion detection under RFC 9002 §7.6.

The assembly at `7edd634ad469784a42281666cf78961955f5ccfc` built and linked in
all seven development profiles. The runner manifest has SHA-256
`6fbd2888f974f19e0ea66e9afa7cdbbd35509a67fabc8dcf96621462142360bc`.
Independent linked symbol extraction located the two incoming calls and all
eight nested call sites in every profile. The extracted descriptor sequence
starts 376 bytes from entry on ARM64, 445 bytes on x86-64, and 408 bytes on
RV64GC.

The focused fixture ran the actual constructor on Linux x86-64, Linux ARM64,
Linux RV64GC, and macOS ARM64. It verified an exhausted slot table, successful
creation with a reused dirty ring, and TLS allocation exhaustion after sent-ring
allocation. The failure outcome restores temporary ownership, leaves the
released ring reusable, and advances the state-backed generator as documented.

| Scope | Checked evidence |
|---|---|
| Portable descriptor layout and initialization | [Reference](../../lean/Reference/QuicConnNewHistory.lean) and [proof](../../lean/Proofs/QuicConnNewHistory.lean). The 24 descriptor bytes all become zero and bytes outside them are preserved for arbitrary initial memory. Buddy block bounds and record separation are arithmetic consequences of the existing capacity formula. |
| ARM64 | [Fetched five-instruction execution](../../lean/Proofs/QuicConnNewHistoryARM64Fetch.lean) under the declared instruction image and ordinary memory permissions. The final store is fetched from memory after the pair store. The exact interpreter result includes both stores and the continuation PC. |
| x86-64 | [Fetched six-instruction execution](../../lean/Proofs/QuicConnNewHistoryX86Fetch.lean) with a disjoint code image. The descriptor stores preserve that image, and the final state has the expected memory, status, PC and integer-register frame. |
| RV64GC | [Pinned Sail fetch and decode](../../lean/Proofs/QuicConnNewHistoryRVFetch.lean) for each of the eight instructions with ordinary mapped RAM grants, Zca enabled and Zicfilp disabled. |

The scoped proof modules passed Lean 4.29.1 and fresh kernel replay. Their
axiom audits report `propext`, `Classical.choice`, and `Quot.sound` as
applicable. The portable byte model uses ETHLIB ByteOrder pinned to
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.

Full entry-to-return `equal` remains open. The constructor calls
`quic_alloc_slot`, which clears a slot and advances its generation, and
`quic_heap_alloc` twice, which scans, unlinks, and splits buddy blocks.
The resource-limit path calls `quic_conn_free`, whose actual `quic_heap_free`
calls release and coalesce any reserved block. The connection ID path calls
`quic_random`, which advances the state-backed generator and calls
`crypto_sha256` and `quic_copy`. Checked end-to-end contracts for those
ownership and generator transitions are outstanding. A complete theorem also
requires composing the linked call sites with the existing scoped work for
`quic_conn_index`, `quic_heap_room`, and `quic_zero`. The RV64GC descriptor
retirement and byte effects remain open.

# QUIC connection cleanup verification

[Connection cleanup requirements](../reference/connections.md#function-quic_conn_free)
define the explicit state and connection-offset inputs, heap ownership, and
successful slot release. The packet history counter does not determine
ownership. An allocated history with zero entries still needs to be released.

The assembly commit `f7fb4a56dbcb6a818a0f73e30863ecc870a3c393` built and
linked in all seven development profiles. The runner manifest has SHA-256
`d3580400da9ca1d24c29499a0341e571f5cc127dae698e898c225e79c28ca557`.
Independent linked extraction checks both direct callers (constructor rollback and connection retirement)
and eight nested call sites per profile in the audit with SHA-256
`1461f6f9bddf4c6a85ffd7b8ee0ea060e2ca62985ed28708f527c6c7634d79ce`.
The [ARM64 proof binding](../../tests/verification/check_conn_free_arm64_binding.py) checks the dispatch instruction bytes and branches
against the audit and confirms that both release calls target the linked
`quic_heap_free` entry.

The [focused fixture](../../tests/verification/quic_conn_free_vectors.c)
passed on Linux x86-64, ARM64, and RV64GC, and on native macOS ARM64.
It exercised teardown with no sent ring, a ring with no history allocation,
an allocated history with zero entries, and a nonempty history with a stream.
It also exercised dirty ring reuse and constructor rollback after TLS allocation
exhaustion, with a live buddy block named by the stale trailer. The test
checks that the live buddy survives and the temporary sent ring is released.

The [independent expectation](../../lean/Expected/QuicConnFree.lean) was
sealed before the proof candidate. The seal has SHA-256
`4f3f2a4233cf65a1d5915428832b09fd3d494384424870dd1f7200ee5ca023be`.
The [ARM64 proof](../../lean/Proofs/QuicConnFreeARM64.lean) covers fetched
execution of offsets 48 through 87 in the exact Linux, macOS, and Windows
ARM64 images. With no ring it reaches the token cleanup without reading a
trailer. With an empty trailer offset it enters the heap release for the
ring. With a nonzero trailer offset it enters the heap release for the
history first and saves the ring offset across the call. If the heap release
returns to the linked continuation with the saved register and executable
image intact, execution enters the heap release for the ring. The dispatch
theorems preserve memory up to the dependency entry and establish the linked
return address and ABI argument. Lean 4.29.1 rebuilt the proof against the
sealed expectation. Fresh kernel replay passed with `propext`,
`Classical.choice`, and `Quot.sound` as the only reported axioms.

Full `equal` remains open on every profile. The proof stops at dependency
boundaries. A complete theorem requires checked effects for the actual linked
`quic_heap_free` and `quic_stream_free`, as well as proof of the enclosing
cleanup and its ABI frame. Fetched x86-64 and RV64GC dispatch execution is open.

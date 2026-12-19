# quic_crypto_out

The [TLS contract](../reference/tls.md#function-quic_crypto_out) describes
one operation on the transcript and the selected CRYPTO queue. Both
appends must fit before the function can request storage. A capacity
failure returns 1 and a failed allocation returns 2. In both cases all
state bytes retain their entry values.

## Reference and ownership

The [reference](../../lean/Reference/QuicCryptoOut.lean) uses mathematical
addition for both capacity tests. A missing send buffer has zero queued
bytes even if its other slot words are stale. A successful allocation
resets the sent offset. Reusing a buffer preserves the sent offset.

The caller supplies a [live heap and slot](../../lean/Expected/QuicCryptoOutLayout.lean),
a readable request and the full message extent. The transcript starts
after the count word at offset 720 in the TLS payload. An existing send
block holds at least 4080 payload bytes. The inputs may overlap one
another. The caller separates them from writable state and stack.

For a validated handshake message, the [appendUpstream theorem](../../lean/Proofs/QuicCryptoOutMath.lean)
identifies the transcript prefix after the append with the result of
ETHLIB's Transcript.append. The caller handles parsing and installs the
synthetic message hash for a retry before entry. The machine result
also covers arbitrary message bytes.

## Execution

The [linked image](../../lean/Expected/QuicCryptoOutLinked.lean) records
ten incoming calls from the four handshake builders and both outgoing
calls, including argument setup and continuation bytes. The proof uses
the checked quic_heap_alloc and quic_tls_append executions at their
respective call sites. On RV64 the fetch image also covers the halfword
after the compressed return.

The [requirements](../../lean/Expected/QuicCryptoOutMachine.lean) cover
termination and every first return. The execution bound is 1600 plus
14 instructions per requested byte, including callee work. The proof
establishes the status, every state byte, preservation outside state
and stack, the return convention and the layout for the next call.
All previously live blocks remain live.

The [public projection](../../lean/Expected/QuicCryptoOutEntry.lean)
includes the request, transcript count, send offset to the payload,
effective queue length and allocator start, top and free lists. With
the same buffer geometry and public inputs, changing message or
transcript contents preserves the trace and every additive cost over
its observations.

The completed proofs cover Linux, macOS and Windows on
[ARM64](../../lean/Proofs/QuicCryptoOutARM64Complete.lean) and
[x86-64](../../lean/Proofs/QuicCryptoOutX86Complete.lean), and Linux
on [RV64](../../lean/Proofs/QuicCryptoOutRISCV64Complete.lean).

The [vectors](../../tests/verification/quic_crypto_out_vectors.c)
exercise all three spaces, allocation and reuse, exhausted storage,
empty messages, exact fills, overflow and stale counts. They compare
the entire state and guards and check both inputs for changes.

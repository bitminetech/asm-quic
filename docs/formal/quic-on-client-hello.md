# quic_on_client_hello

The [reference](../../lean/Reference/QuicOnClientHello.lean) parses the
ClientHello body and checks the offers required by the
[server handler](../reference/tls.md#function-quic_on_client_hello).
It prefers an accepted X25519 share over a secp256r1 share. A first
retry request is a successful selection with zero key length. A second
retry request fails.

## Publication and rollback

The handler keeps the candidate share and transport payload bounds
private until it finishes checking the offers. It invokes
[quic_tp_read](quic-tp-read.md) with the saved payload. If that call
succeeds, the handler stores the group, the state-relative key offset
and the key length in the TLS block. The [offset proof](../../lean/Proofs/QuicOnClientHelloSelection.lean)
recovers the borrowed address from the state base for an accepted share.
The caller keeps the input live until the server consumes that share.

The [result](../../lean/Expected/QuicOnClientHelloResult.lean) specifies
the 2,120-byte connection prefix and the entire 8,176-byte TLS block.
On any error the [delivery proof](../../lean/Proofs/QuicOnClientHelloDelivery.lean)
preserves all bytes outside the private stack and the 4,096-byte scratch
region at work offset 8,024. The input is preserved on both paths.
The caller bounds the input by 4,080 bytes and leaves at least 65,535
address values above the end pointer for unchecked length additions.

## Execution and disclosure

The [link checker](../../tests/verification/check_on_client_hello_linked.py)
matches the incoming call from quic_tls_message and all 19 outgoing sites
to the same artifact. There are twelve calls to quic_rd16, four to
quic_rd8 and one each to quic_sigalgs_ok, quic_alpn_libp2p and quic_tp_read
in the linked code. The [execution relation](../../lean/Expected/QuicOnClientHelloExecution.lean)
uses the live machine state at each nested call. The proof establishes
progress, unique first return, ABI restoration, scoped accesses and a
bound of 376 times the message length plus 1,412 modeled instructions
including nested calls.

The [public relation](../../lean/Expected/QuicOnClientHelloPublic.lean)
allows different random bytes under matching valid prefixes. It fixes
the cipher suites, extension framing, versions, supported groups,
signature algorithms and ALPN. Share contents may vary within matching
entry layouts. Ignored extension contents may also vary. Transport
parameters follow the reader's public relation, including the results
of connection ID comparisons. With a common reader plan, memory layout,
retry decision input, prior transmit limit and public transport context,
the two executions have equal status and identical instruction, data
access and nested traces. For malformed prefixes the relation requires
identical input and context.

| Targets | Expected machine | Proof |
| --- | --- | --- |
| Linux, macOS and Windows x86-64 | [Machine](../../lean/Expected/QuicOnClientHelloX86Machine.lean) | [Equal](../../lean/Proofs/QuicOnClientHelloX86Equal.lean) |
| Linux, macOS and Windows ARM64 | [Machine](../../lean/Expected/QuicOnClientHelloARM64Machine.lean) | [Equal](../../lean/Proofs/QuicOnClientHelloARM64Equal.lean) |
| Linux RV64GC | [Machine](../../lean/Expected/QuicOnClientHelloRISCV64Machine.lean) | [Equal](../../lean/Proofs/QuicOnClientHelloRISCV64Equal.lean) |

The [examples](../../lean/Proofs/QuicOnClientHelloClaim.lean) instantiate
the linked call maps, memory geometry and reference results on each
profile for acceptance and a late transport rejection. Machine execution
assumes the specified image, memory and platform grants. The examples
do not construct a full loaded OS machine state.

The [reference vectors](../../tests/verification/QuicOnClientHelloReferenceVectors.lean)
cover 592 cases, including truncated headers, both retry settings, key
preferences, rejected transport parameters and the maximum body length.
The [linked harness](../../tests/verification/check_on_client_hello_linked_vectors.py)
checks the fetched image digest before running the extracted core on
Linux. The [comparison](../../tests/verification/quic_on_client_hello_vectors.c)
covers status, 16 KiB of state and guards around the scratch area.

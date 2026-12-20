# quic_on_ee

The [reference](../../lean/Reference/QuicOnEE.lean) checks the outer
length and processes each extension header and payload. It requires a
single nine-byte ALPN selection for libp2p and one transport extension.
The [caller contract](../reference/tls.md#function-quic_on_ee) gives the
error precedence and the required memory regions.

## When the connection changes

The handler saves the bounds of the first transport payload. It calls
[quic_tp_read](quic-tp-read.md) only after checking the complete block.
This ordering matters when a valid transport extension precedes a
truncated header, a duplicate or a missing ALPN. All these paths leave
the connection unchanged. The transport reader also preserves the
connection when it rejects the saved payload.

The [slice proof](../../lean/Proofs/QuicOnEEReader.lean) shows that
the live pointers delimit the selected bytes even if other extensions
follow. The [return proof](../../lean/Proofs/QuicOnEEReaderSlice.lean)
separates the reader stack from the handler's saved registers.
The [result](../../lean/Expected/QuicOnEEResult.lean) includes the exact
2,120-byte connection prefix, the decoded state, status, ABI restoration
and preservation outside the authorized memory. A nonzero return permits
changes only to private stack space and nine scratch bytes at offset
8,024 of the TLS work area.

## Execution and disclosure

The [linked image check](../../tests/verification/check_on_ee_linked.py)
matches the call from quic_tls_message and all five outgoing sites against
the same linked artifact. Three sites call quic_rd16. The other two call
quic_alpn_libp2p and quic_tp_read. The [execution relation](../../lean/Expected/QuicOnEEExecution.lean)
uses the live CPU at each nested entry. Each proof establishes progress,
a unique first return, scoped accesses and a bound of 340 times the
message length plus 1,050 modeled instructions including nested calls.

The [two-run relation](../../lean/Expected/QuicOnEEPublic.lean) fixes
extension framing and ALPN bytes. Ignored payloads may differ. Transport
parameters follow the reader's public relation, which permits different
reset tokens and connection IDs with the same disclosed comparison
results. With the same memory layout, linked reader plan, public context
and previous send limit, both runs have the same status and trace of
instruction addresses, data accesses and nested events.

| Targets | Expected machine | Proof |
| --- | --- | --- |
| Linux, macOS and Windows x86-64 | [Machine](../../lean/Expected/QuicOnEEX86Machine.lean) | [Equal](../../lean/Proofs/QuicOnEEX86Equal.lean) |
| Linux, macOS and Windows ARM64 | [Machine](../../lean/Expected/QuicOnEEARM64Machine.lean) | [Equal](../../lean/Proofs/QuicOnEEARM64Equal.lean) |
| Linux RV64GC | [Machine](../../lean/Expected/QuicOnEERISCV64Machine.lean) | [Equal](../../lean/Proofs/QuicOnEERISCV64Equal.lean) |

The [examples](../../lean/Proofs/QuicOnEEClaim.lean) instantiate the
linked call maps, memory layout and reference results for success and
late rejection on every profile. Machine execution assumes the stated
loading, memory and platform grants. The examples cover the input and
layout conditions. They do not construct a complete OS machine state.

The [Lean vector generator](../../tests/verification/QuicOnEEReferenceVectors.lean)
produces 652 records covering both extension orders, Retry, prior
token and credit, offset shifts, duplicates, missing fields and
truncation. The [linked core harness](../../tests/verification/check_on_ee_linked_vectors.py)
checks the fetch digest and runs the extracted code with its nested
calls on Linux, using QEMU for ARM64 and RV64GC.

# quic_on_cr

The [TLS contract](../reference/tls.md#function-quic_on_cr) gives the
caller responsibility for the aligned packet window, two-word span and
eight-byte output. The caller supplies a validated extent through the end
offset and keeps code, stack and output separate from the inputs. The
message itself can be malformed.

## Reference

The [Lean reference](../../lean/Reference/QuicOnCR.lean) uses the pinned
ETHLIB TLS decoder for the complete CertificateRequest body, extension
placement, uniqueness and signature vector. It selects the profile's
P-256 scheme and translates rejection into a QUIC crypto error. The
status is zero for every completed decision. Only the caller updates
the handshake stage.

## Execution

The [machine statements](../../lean/Expected/QuicOnCRMachine.lean)
quantify over all first returns. The [linked code](../../lean/Expected/QuicOnCRLinked.lean)
includes the setup, direct call and continuation in quic_tls_message.
The RV64 fetch image includes two bytes beyond the compressed return.
No path calls another function. On x86-64 the function saves two registers
below the return address. The other two implementations use no stack.
The output word is the only write outside this scratch space.

The [parser proof](../../lean/Proofs/QuicOnCRBody.lean) bounds the work
of the outer scan, the repeated scans of earlier extension headers and
the signature loop. Each transition executes at most 20 instructions.
The instruction bound adds nine for entry and return. Each ISA proves
the instruction fetch and data accesses for every transition.

The [public fields](../../lean/Expected/QuicOnCRPublic.lean) comprise the
span and addresses, framing bytes, extension types and signature vector.
Two runs agreeing on these fields follow the same instruction and memory
trace. Context data and opaque extension payloads can vary. The timing
claim covers additive costs assigned to the recorded events.

The [vectors](../../tests/verification/quic_on_cr_vectors.c) check framing,
alert priority, extension types, signature lengths and all eight starting
offsets with guards around the buffers.

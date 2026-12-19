# quic_tp_read

The [caller contract](../reference/tls.md#function-quic_tp_read) permits
malformed input. The [reference](../../lean/Reference/QuicTPRead.lean)
decodes the ID and length with ETHLIB. It accepts longer encodings and
requires an integer to fill its entire value. It tracks the recognized
IDs from 0 through 16 and skips unknown extensions. It consumes a
server's preferred address as an opaque field.

## Staging and rollback

The implementation keeps nine 64-bit limits in the same order as the
connection fields from `C_P_IDLE` through `C_P_CID_LIMIT`. The optional
16-byte reset token follows those words in private stack space. A
successful token parse sets bit 2 in the seen mask. Only after the loop
and the required ID checks does the reader copy the fields to the
connection, publish the token if present, and raise `C_TX_MAX` if needed.
The [reference proofs](../../lean/Proofs/QuicTPRead.lean) show that a
transport parameter error preserves the original state and that half the
wire length rounded down suffices as an iteration bound.

The [connection view](../../lean/Expected/QuicTPReadData.lean) specifies
each byte of the 2,120-byte prefix. The
[readback proof](../../lean/Proofs/QuicTPReadData.lean) shows that all
staged values fit, that reading the published words and token gives the
reference state, and that rejection preserves every byte of the prefix.
The successful update leaves all bytes outside the ten words, token
storage and token flag byte unchanged.

| ISA | Frame including incoming stack return | Limits offset from adjusted SP | Token offset |
| --- | ---: | ---: | ---: |
| x86-64 | 256 | 96 | 168 |
| ARM64 | 256 | 160 | 232 |
| RV64GC | 272 | 176 | 248 |

## Disclosure

The [two-run reference proof](../../lean/Proofs/QuicTPReadDisclosure.lean)
allows equal-length reset tokens, ignored preferred addresses and unknown
parameter values to differ. It checks that the status and sequence of
parameter decisions agree, including rejection. The concrete pair accepts
two different 16-byte token values and installs the respective tokens.
The owner must protect token storage and the private stack.

## Executable binding

The [map](../../lean/Expected/QuicTPReadLinked.lean) records both TLS
callers, all instruction offsets, three varint calls, three ID comparisons
and the token copy call on x86-64 and RISC-V. ARM64 copies the token
directly. The [site proofs](../../lean/Proofs/QuicTPReadLinked.lean)
check the call encodings, their destinations under a common slide and
the nested setup and continuation windows. The
[artifact checker](../../tests/verification/check_tp_read_linked.py)
compares both incoming calls and matches the nested calls to the
callee registrations from the same build. The last RV64GC instruction
is a compressed return. Its four-byte fetch includes two padding bytes.

The [vector generator](../../tests/verification/QuicTPReadReferenceVectors.lean)
provides 247 records, including late errors after limits and reset tokens,
Retry, both roles and all token alignments. The
[linked test](../../tests/verification/check_tp_read_linked_vectors.py)
runs the target's linked core bytes on Linux. It checks the status, the
entire connection prefix and guard words.

Whole-function machine equivalence remains open. The reference proof
covers parser decisions. The instruction and access traces, callee
preconditions, memory frame, ABI and first return still require proofs
against the pinned machines.

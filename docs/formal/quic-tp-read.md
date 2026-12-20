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

The [public input relation](../../lean/Expected/QuicTPReadPublic.lean)
distinguishes the widths of the two header integers. Equal numeric
values and equal total header lengths would still permit the ID and
length to exchange encoding widths. The
[proof](../../lean/Proofs/QuicTPReadPublic.lean) allows different
connection IDs with equal lengths and comparison results. It also
exhibits two private tokens that differ inside the first decoder window.

## Nested calls

The [window proof](../../lean/Proofs/QuicTPReadWindow.lean) relates
decoding the first eight available bytes to decoding the entire suffix.
The [operand proofs](../../lean/Proofs/QuicTPReadOperands.lean) relate
the byte spans to the decoder, connection ID comparison and token copy.
The [stack layout](../../lean/Proofs/QuicTPReadSlots.lean) separates
the decoder's input, count and output from the staged fields.

For each [x86-64](../../lean/Proofs/QuicTPReadX86Vget.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64Vget.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64Vget.lean) decoder call,
two admitted entries with equal public arguments have matching fetched
traces and bounded normal returns. Given the reader's platform grants,
frame, nonempty segment and input registers, the window proofs cover
the range check, byte copy, argument setup, call and first decoder
return. They establish the live decoder entry conditions and recover
the status, width and value from the decoder contract. Each of the
three sites takes at most 128 instructions through that return on
[x86-64](../../lean/Proofs/QuicTPReadX86DecodeWindow.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64DecodeWindow.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64DecodeWindow.lean).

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
provides 494 records. It runs each of 247 inputs with and without an
existing reset token. The second initial state also sets the high bit
of the prior send limit to check unsigned comparison. Cases include late
errors after limits and reset tokens, Retry, both roles and all token
alignments. The
[linked test](../../tests/verification/check_tp_read_linked_vectors.py)
runs the target's linked core bytes on Linux. It checks the status, the
entire connection prefix and guard words.

The [layout witnesses](../../lean/Proofs/QuicTPReadWitness.lean) cover
both callers, both roles and successful and failing wire inputs on
every profile. The [route theorem](../../lean/Proofs/QuicTPReadRoute.lean)
proves uniqueness once a checked path reaches the caller's return address.

## Machine proofs

The [loop invariant](../../lean/Proofs/QuicTPReadLoop.lean) relates the
remaining bytes to the cursor, preserves the caller's connection and
records the staged words. The [seen mask](../../lean/Proofs/QuicTPReadMask.lean)
tracks each accepted ID. Each successful field decode advances the cursor
by at least two bytes, including when the value is empty.

For empty input, the machine proofs cover entry through the unique first
return on [x86-64](../../lean/Proofs/QuicTPReadX86Empty.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64Empty.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64Empty.lean).
Under the loaded-entry conditions, the reader rejects the missing initial
source connection ID with status 8. It restores the caller's ABI state and
preserves every byte outside its scratch space. Two such executions with
the same buffer layout have the same instruction and memory trace.

For a nonempty input with a truncated first ID, the proofs for
[x86-64](../../lean/Proofs/QuicTPReadX86Truncated.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64Truncated.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64Truncated.lean) cover the
unique first return in at most 184 instructions, including the decoder.
They establish status 8, ABI restoration and the same rollback guarantee.
The two-run theorem permits different bytes with matching public framing.
The [example](../../lean/Proofs/QuicTPReadTruncatedID.lean) uses two
different two-byte prefixes of four-byte encodings.

When the first ID decodes but its length is missing or truncated, the
[x86-64](../../lean/Proofs/QuicTPReadX86Malformed.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64Malformed.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64Malformed.lean) proofs
establish the same guarantees within 329 instructions. A missing length
skips the second decoder call. The [public framing proof](../../lean/Proofs/QuicTPReadBadSize.lean)
ensures that both runs take the same path.

For a decodable header, the proofs on
[x86-64](../../lean/Proofs/QuicTPReadX86Header.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64Header.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64Header.lean) recover the ID,
length and value pointer within 281 instructions from the loop head.
The [header proof](../../lean/Proofs/QuicTPReadHeader.lean) relates the
unsigned length comparison to the reference parser's bounds check.

The machine proofs cover both outcomes of the length check. The
[framing cases](../../lean/Proofs/QuicTPReadFraming.lean) include an
oversized first value even if both header integers decode. For every
input on which the reference cannot extract a complete first field,
the combined [x86-64](../../lean/Proofs/QuicTPReadX86FirstField.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64FirstField.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64FirstField.lean) proofs
establish a unique first return in at most 336 instructions, status 8,
ABI restoration, reference agreement, rollback and equal public traces.
The [oversize example](../../lean/Proofs/QuicTPReadOversize.lean) uses
different declared lengths that both exceed the available input.

For complete fields the reader computes a bounded value span and tests
whether it recognizes the ID. The [extension proof](../../lean/Proofs/QuicTPReadExtension.lean)
allows arbitrarily many unknown fields before an arbitrary suffix.
Skipping each field takes at most 296 instructions. The cursor advances
even for empty values. The paired machine proofs for
[x86-64](../../lean/Proofs/QuicTPReadX86Extensions.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64Extensions.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64Extensions.lean) cover the
entire run when the suffix is empty or malformed. They give a bound of
148 instructions per input byte plus 336 and establish the rejection
guarantees for both runs with the same trace. The
[example](../../lean/Proofs/QuicTPReadExtensionFailure.lean) repeats an
unknown ID with different ignored bytes before an oversized field.

For recognized IDs the machine proofs test the seen mask, reject
duplicates and mark the ID before selecting the handler. A fresh field
reaches its handler in at most 311 instructions. The handlers for
disable_active_migration (12) and preferred_address (13) check the
payload length and the connection role, respectively. The proof for
ID 13 follows the library's role check and skip behavior. It does not
establish validation of the preferred address structure.

The [iteration relation](../../lean/Proofs/QuicTPReadIteration.lean)
allows unknown IDs, IDs 12 and 13, and repeated recognized IDs.
The paired [x86-64](../../lean/Proofs/QuicTPReadX86Stops.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64Stops.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64Stops.lean) proofs cover
these runs through the first return when a field is rejected, framing
fails or input ends without ID 15. They establish status 8, rollback,
ABI restoration and identical public traces in at most 158 instructions
per input byte plus 336. The example accepts ID 12, skips an unknown
field and rejects a second ID 12.

The [integer proof](../../lean/Proofs/QuicTPReadInteger.lean) relates
the pointer returned by the decoder to complete consumption of a field.
The machine proofs cover all eleven integer IDs, including rejection of
empty, truncated and trailing input, all six range checks, conversion of
the ACK delay to microseconds, and the two paths that skip a decoded value.
The [staging proof](../../lean/Proofs/QuicTPReadLimitSlot.lean) shows
that each store leaves the other limits, token and connection intact.

The combined [x86-64](../../lean/Proofs/QuicTPReadX86Numeric.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64Numeric.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64Numeric.lean) proofs extend
the paired rejection runs to arbitrary sequences of integer, option and
unknown fields. They establish a bound of 240 instructions per input byte
plus 336. The [example](../../lean/Proofs/QuicTPReadNumeric.lean) stages a
65 ms ACK delay and then rejects a zero UDP payload limit.

For fresh IDs 0, 15 and 16, the machine proofs check the role, retry flag
and length where applicable. The reader copies up to 20 bytes to its
private frame. The [connection view](../../lean/Proofs/QuicTPReadIdentity.lean)
supplies the expected ID and length. The [x86-64](../../lean/Proofs/QuicTPReadX86CIDExecute.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64CIDExecute.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64CIDExecute.lean) proofs use
the registered `quic_cid_is` execution, including the tail transfer to
`quic_equal` when the lengths match. Given the code and memory grants,
the comparison returns to the reader with the reference result in its
output word. Its trace is identical for equal public layouts and lengths,
and takes at most 10 instructions per received ID byte plus 21.
The [x86-64 direction flag](../../lean/Proofs/QuicTPReadX86CIDDirection.lean)
is preserved on both the direct return and the tail-call path.

On return the reader clears four staging words and tests the result.
The paired proofs for [x86-64](../../lean/Proofs/QuicTPReadX86IdentityRuns.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64IdentityRuns.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64IdentityRuns.lean) cover
sequences of fields without a fresh reset token that reach a rejected
field, malformed framing or end of input without ID 15. They prove
rollback, status 8, ABI restoration and identical public traces up to
the unique first return in at most 240 instructions per input byte plus
336.

## Complete scans and rejection

For a fresh reset token (ID 2), the reader checks the role and requires
exactly 16 bytes. ARM64 loads the two words directly. On x86-64 and
RV64GC, unaligned sources use a byte loop. Aligned sources enter the
registered `quic_copy` image. The [x86-64 call](../../lean/Proofs/QuicTPReadX86CopyRun.lean)
and [RISC-V call](../../lean/Proofs/QuicTPReadRISCV64CopyTail.lean)
use the live count, addresses and return PC. The RISC-V proof also
checks that the RAM backing protected bytes survives the copy.

The [scan relation](../../lean/Proofs/QuicTPReadScan.lean) connects an
arbitrary sequence of fields to the fuel-bounded reference parser.
The [x86-64](../../lean/Proofs/QuicTPReadX86Parsed.lean),
[ARM64](../../lean/Proofs/QuicTPReadARM64CopyRun.lean) and
[RV64GC](../../lean/Proofs/QuicTPReadRISCV64Parsed.lean) rejection
theorems cover every input for which the reference parse returns
`none`, including missing required IDs and failures after a reset token.
Given the entry and nested-call grants and the public input relation,
both runs return status 8 with the same trace and restore the ABI.
Every byte outside private scratch is unchanged. The first return is
unique and costs at most 240 instructions per input byte plus 352.

## Whole-function equivalence

The [machine contract](../../lean/Expected/QuicTPReadMachine.lean)
specifies a unique first return, ABI restoration, exact status, every byte
of the connection prefix and preservation outside the connection and
scratch space. The input may be malformed. The caller supplies the
linked images, register and memory setup, permissions and the applicable
platform guarantees for each child. The RISC-V model also requires
translation and ordinary RAM access for the mapped code, arguments
and scratch space.

| Target profiles | Expected statement | Proof |
| --- | --- | --- |
| Linux, macOS and Windows x86-64 | [Machine](../../lean/Expected/QuicTPReadX86Machine.lean) | [Equal](../../lean/Proofs/QuicTPReadX86Equal.lean) |
| Linux, macOS and Windows ARM64 | [Machine](../../lean/Expected/QuicTPReadARM64Machine.lean) | [Equal](../../lean/Proofs/QuicTPReadARM64Equal.lean) |
| Linux RV64GC | [Machine](../../lean/Expected/QuicTPReadRISCV64Machine.lean) | [Equal](../../lean/Proofs/QuicTPReadRISCV64Equal.lean) |

On success, the [publication invariant](../../lean/Proofs/QuicTPReadPublication.lean)
relates all nine staged limits to the reference bytes. The reader
[publishes a received token and sets its flag](../../lean/Proofs/QuicTPReadFlagBytes.lean),
then [takes the maximum](../../lean/Proofs/QuicTPReadTransmit.lean)
of the previous send limit and the peer's initial data limit. It
preserves the old token and flag when ID 2 is absent.

The paired executions share the public layout, role, Retry state, ID
lengths, parser framing, disclosed field values and comparison results,
and previous send limit. Their traces include the reader's instruction
addresses and data accesses and the child traces. Both executions
return the same status with the same trace. The complete trace costs
at most 240 instructions per input byte plus 512, including the
nested calls and return. This is a bound in the ISA models.

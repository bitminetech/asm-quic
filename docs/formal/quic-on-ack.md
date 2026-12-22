# quic_on_ack

The [handler](../reference/recovery.md#function-quic_on_ack) processes one
accepted ACK. The parser owns range validation and delay decoding. This
proof starts at the linked ACK entry with the request and range pointers
already in the core ABI registers.

## Reference and scope

[Batch.result](../../lean/Expected/QuicOnAckBatch.lean) is the byte-level
reference for the registered claim. It threads the complete arena through
the ACK. Record retirement and loss detection use the portable effects of
the two registered operations. The [delivery relation](../../lean/Expected/QuicOnAckLimits.lean)
requires agreement with that reference at every address outside the
reserved stack scratch area. The status is zero.

* A zero count returns immediately. Otherwise the first pair supplies
  the largest packet number. The selected space advances monotonically,
  including the first ACK of packet zero. Each covered history row gets
  its acknowledged bit set.
* The [receipt scan](../../lean/Reference/QuicOnAckReceipts.lean) distinguishes
  a retained, previously unacknowledged non-eliciting packet from a retired
  eliciting packet. The former can supply the largest send time. A sample
  also requires new eliciting evidence from the live ring. The
  [timing decision](../../lean/Expected/QuicOnAckTiming.lean) skips unset and
  reversed clocks. Initial and Handshake spaces use zero delay.
* Each newly covered live record passes through frame and flight accounting
  at its own physical slot. Loss detection sees the updated history, ring
  and RTT estimate. Each window update uses the same pre-ACK underuse bit.
  A second pass clears pending batch marks. The ring drops the retired
  prefix before the peer validation check.
* A first Handshake ACK can rearm the timer without retiring a packet.
  In that case the PTO count stays unchanged. With new acknowledgements
  the server, confirmation and Handshake checks determine whether the
  counter resets. The final timer word uses the RFC 9002 timer reference.

The [agreement proof](../../lean/Proofs/QuicOnAckAgreement.lean) relates the
largest-ACK and history projections to [process](../../lean/Reference/QuicOnAckBatch.lean)
for a matching prior largest value and validated packet numbers. It also
identifies the live packets selected by the reference range filter. The
[accounting proof](../../lean/Proofs/QuicOnAckAccount.lean) covers slot
separation, retirement effects and the published head, count, backoff and
deadline. The registered theorem compares against the byte reference.
The separate [abstract state model](../../lean/Reference/QuicOnAck.lean)
also supplies the whole-arena test oracle. The projections above do not
establish a general isomorphism between all abstract and concrete states.

## Entry and execution

The trusted caller supplies aligned, disjoint storage with independent
extents, a live connection, an accurate ring and trailer, consistent
chronological history, and exclusive access for the duration of the call.
[Batch.Valid](../../lean/Expected/QuicOnAckBatch.lean) requires the memory
decodings and the necessary frame ownership at portable retirement
prefixes. [PostStorage](../../lean/Expected/QuicOnAckPostScan.lean) requires
the detector snapshot and handler storage at the portable state following
any sample. A history-only ACK that reaches cleanup also needs a valid
head in the allocated ring. These are caller obligations. This isolated
proof does not derive them from the parser or send path.

The platform supplies the mapped code, immutable fetch bytes, stack
alignment, read and write permissions and return convention. RV64 adds
register availability, address translation, physical backing and the
platform footprint. The [geometry](../../lean/Expected/QuicOnAckContract.lean)
reserves the caller's frame plus nested workspace. The instruction bound
in Batch.budget includes both scans, each range search, frame callbacks,
the detector budget and the remaining children. The assumed execution
model has no asynchronous mutations, callbacks into this handler or OS
operations.

The [machine requirements](../../lean/Expected/QuicOnAckMachine.lean)
quantify over first returns. Each execution has a unique terminal state,
a fetched route, a bounded trace, ABI restoration, and preservation of
bytes outside state and stack scratch. The two-run theorem compares the
entire nested trace, including control and addresses. Public inputs include
layout, packet metadata, ranges, roles, timing, accounting and the public
child inputs at corresponding portable states. Payload and key bytes can
differ. Physical cache, speculation and wall-clock timing are outside
the ISA observation model.

| ISA | Expected statement | Proof | Fetch bytes |
| --- | --- | --- | ---: |
| x86-64 | [Machine](../../lean/Expected/QuicOnAckX86Machine.lean) | [Equal](../../lean/Proofs/QuicOnAckX86Equal.lean) | 944 |
| ARM64 | [Machine](../../lean/Expected/QuicOnAckARM64Machine.lean) | [Equal](../../lean/Proofs/QuicOnAckARM64Equal.lean) | 872 |
| RV64 | [Machine](../../lean/Expected/QuicOnAckRISCV64Machine.lean) | [Equal](../../lean/Proofs/QuicOnAckRISCV64Equal.lean) | 752 |

## Checks

The [binding check](../../tests/verification/check_on_ack_linked.py)
matches the loaded symbol, instruction boundaries, incoming call,
ten nested sites and continuations with the [linked maps](../../lean/Expected/QuicOnAckLinked.lean).
Each of the eight child registrations must match the same source and
artifact. Linux supplies all three ISAs. macOS and Windows supply x86-64
and ARM64.

[Concrete witnesses](../../lean/Proofs/QuicOnAckWitness.lean) cover the
linked layouts and portable storage conditions for empty, duplicate,
first Handshake and history-only ACKs, each with two private tag bytes.
They do not construct the entire platform environment.

The [Lean generator](../../tests/verification/QuicOnAckReferenceVectors.lean)
emits 2,304 cases. The [harness](../../tests/verification/quic_on_ack_vectors.c)
runs each with two private fills and checks the status, unchanged request
and range array and all 12 KiB of state. The [linked runner](../../tests/verification/check_on_ack_linked_vectors.py)
executes the extracted core text on Linux, using QEMU for ARM64 and RV64.
Native macOS and Windows loader execution is outside this vector check.

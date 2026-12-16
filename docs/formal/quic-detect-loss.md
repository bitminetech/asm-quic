# Loss detection in one packet number space

The [RFC 9002 reference](../../lean/Reference/QuicDetectLoss.lean) uses
mathematical microseconds. It applies the packet threshold of three and
the time threshold of nine eighths with a one-millisecond floor. The
[byte-level result](../../lean/Expected/QuicDetectLossEffect.lean) relates
each visited slot to the corresponding reference prefix. Each loss invokes
[retirement](quic-record-gone.md) with the loss flag. Surviving eligible
packets contribute to the minimum deadline. A deadline outside the timer
domain encodes as `NONE`.

The history cursor advances across all packet number spaces. Acknowledgments
strictly inside a candidate interval break the span. The endpoints must
both elicit acknowledgments and follow the first RTT sample. The proof
relates the running maximum to the reference over all eligible pairs.
NewReno runs before persistent congestion when both apply.

## Entry conditions and scope

The caller supplies a [snapshot](../../lean/Expected/QuicDetectLossInput.lean)
of the ring and sorted history. It must retain all relevant acknowledgments.
An empty ring needs no history storage. The caller provides disjoint heap
storage and the frame handler's queue, stream and allocation invariants at
each applicable reference prefix. These conditions do not establish that
an external producer recorded every acknowledgment.

The [execution contract](../../lean/Expected/QuicDetectLossModel.lean)
requires existence and uniqueness of a first return. Every such return
satisfies the reference, ABI, frame and [work bound](../../lean/Expected/QuicDetectLossCost.lean).
A bad space returns 2 without modifying the node. Missing acknowledgments
clear only the selected timer. The request remains unchanged. The stack
reservation includes the deepest retirement callback and the target's
return slots.

The [public comparison](../../lean/Expected/QuicDetectLossPublic.lean)
uses addresses and sizes, space, ACK presence, timer arithmetic decisions,
slot eligibility, loss and deadline decisions, flight and eliciting flags,
and the history stopping, barrier and span comparisons. It includes the
selected handlers' public projections at the corresponding reference
prefixes. Equal projections imply identical instruction and data-access
histories. Timing covers costs determined by these histories under the
target's value-independent instruction timing assumption. The caller must
protect private data during preparation, invocation and use of results.

## Linked code and registered statements

The [link maps](../../lean/Expected/QuicDetectLossImages.lean) cover setup,
calls and continuations in `quic_on_ack` and `quic_on_loss_timer`. The
[artifact checker](../../tests/verification/check_nested_calls.py) binds the
wrapper to the five callee images, their direct edges, continuation bytes
at the call sites and RV64 fetch padding. Each child needs a checked
`equal` record for the same linked artifact and target.

| ISA | OS | Expected | Proof |
|---|---|---|---|
| ARM64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicDetectLossARM64.lean) | [Theorems](../../lean/Proofs/QuicDetectLossARM64.lean) |
| x86-64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicDetectLossX86.lean) | [Theorems](../../lean/Proofs/QuicDetectLossX86.lean) |
| RV64 | Linux | [Statement](../../lean/Expected/QuicDetectLossRISCV64.lean) | [Theorem](../../lean/Proofs/QuicDetectLossRISCV64.lean) |

The [boundary vector generator](../../tests/generator/detect_loss.py)
emits Lean reference guards and cases for the
[Linux object harness](../../tests/runner/detect-loss-linux.sh).

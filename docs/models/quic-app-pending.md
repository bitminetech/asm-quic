# quic_app_pending

RFC 9002 §7.8 limits congestion window growth when the sender has unused
congestion window because of application or flow control limits. The sender can
query Application frame work independently of current congestion admission.

## ABI

- Role L0. Core ABI in asm-standard at
  `0db3e07f58a9ba89c5b6a46925b179de265ee7e8`, §6.
- Inputs in order: `state` is the read-only portable QUIC state.
  `connection_offset` points to the aligned little-endian 8-byte offset of
  a live connection in that state. `mode` points to an aligned little-endian
  8-byte selector. Zero selects the existing delayed ACK piggyback heuristic.
  Any nonzero value selects the sendability check.
- Output: `pending` points to an exclusively writable, disjoint, aligned
  little-endian 8-byte word. The value is 0 or 1.
- Status is `QUIC_OK`. The call preserves the inputs and all other state.
  The state must be well formed and include an in-bounds, acyclic stream list
  owned by the connection with valid slot indices. Callers synchronize access
  to the borrowed state and output.
- A leaf with no calls or OS operations. x86-64 consumes the incoming return
  slot. ARM64 and RISC-V use no stack.

## Requirements

The sendability check requires an active connection with Application TX keys
installed and the Application space not discarded. In that state it reports
whether the connection has a queued HANDSHAKE_DONE, PATH_RESPONSE,
RETIRE_CONNECTION_ID, MAX_DATA, MAX_STREAMS or keepalive PING, or any eligible
stream can send a frame. A stream needs an assigned ID. RESET_STREAM and
STOP_SENDING count independently of data. MAX_STREAM_DATA counts only while
the receive side is open. A reset send side has no data or FIN work.
Otherwise, nonempty lost ranges are eligible independently of current flow
credit. New bytes require both connection and stream credit. An unsent or
lost FIN is eligible at the written offset after all new bytes have been sent,
even with zero byte credit.

The caller must independently establish active state and usable Application
TX keys before using an empty result as evidence of application or flow
control underuse. This query excludes PTO-only probes, CRYPTO, ACK, packet
space, anti-amplification, history or action capacity, and congestion credit.
The sender must independently account for CRYPTO and PTO work.

The delayed ACK heuristic retains the original connection flags and retire
check, and the original optimistic stream check for assigned IDs. This mode
has no state, TX key or flow-credit gate. Its existing caller already performs
packet-space checks.

The source of the frame and layout requirements is asm-quic at `29b0409c`,
in `include/state.inc` and the send functions. The external requirement is
[RFC 9002 §7.8](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.8).

## Verification evidence

The [Lean reference](../../lean/Reference/QuicAppPending.lean) expresses the
eligibility rules over connection and stream fields. Its
[portable memory contract](../../lean/Expected/QuicAppPending.lean) specifies the
result as a single 8-byte store and uses a finite list witness for the stream
chain. The [portable transition proof](../../lean/Proofs/QuicAppPending.lean)
relates the bounded scan model to the reference for every such list.

The [linked-image audit](../../tests/verification/check_app_pending_linked.py)
checks the leaf bytes in each of the seven development images and both linked
call adapters. `quic_conn_output` passes mode 1 and branches on a true result.
`quic_frames_out` passes mode 0 and branches on a false result. The leaf contains
no calls.

The focused fixture runs 28 input cases in both modes. Its
[Lean replay](../../tests/verification/lean/QuicAppPendingReferenceVectors.lean)
checks all 56 pending results against the reference. The
[Linux fixture](../../tests/verification/check_app_pending_linux.sh) additionally
checks zero status and preservation of the input words, state, and adjacent
output words.

The [ARM64 fetched invocation proof](../../lean/Proofs/QuicAppPendingARM64Run.lean)
checks both modes from entry through return for every finite readable stream
chain. It proves the reference byte outcome, zero status, the register frame,
and an upper bound of 29 instructions per slot plus 28 fixed instructions.
The byte bridge proves read and write agreement for arbitrary words. The
independent reference includes a regression with nonzero low and high bytes.

The [x86-64 fetched invocation proof](../../lean/Proofs/QuicAppPendingX86_64Run.lean)
checks both modes from entry through return for every finite stream chain.
It proves the reference byte outcome and zero status, consumes the original
stack return word, and preserves the other non-scratch general-purpose
registers. The bound is 30 instructions per slot plus 22 fixed instructions.
The byte bridge proves read and write agreement for arbitrary words.
The [RV64 decoder and retirement lemmas](../../lean/Proofs/QuicAppPendingRISCV64Decode.lean)
connect linked instructions to Sail fetch through current guest mappings.
The [RV64 exit proof](../../lean/Proofs/QuicAppPendingRISCV64Exit.lean) checks
both output stores, zero status, and return through the original link
register. Each instruction fetch uses a grant for the current guest state,
including the two fetches after the output store. The
[complete RV64 invocation proof](../../lean/Proofs/QuicAppPendingRISCV64Run.lean)
covers both selectors and every finite readable slot chain. It retires at
most 32 instructions per slot plus 29 fixed instructions, with zero status,
the original return PC and a single physical word store. The
[RV64 byte bridge](../../lean/Proofs/QuicAppPendingRISCV64Portable.lean)
relates that store and every mapped read to the portable outcome. The
[registered RV64 execution proof](../../lean/Proofs/QuicAppPendingRISCV64Baseline.lean)
proves that every observed instruction fetch fits the linked image, every data
read is authorized by the corresponding live guest mapping grant, and every
observed store writes the caller's eight-byte output word.

The [common baseline requirements](../../lean/Expected/QuicAppPendingBaseline.lean)
define the borrowed regions, public transport fields and access observations.
The target entry and execution relations are stated for
[ARM64](../../lean/Models/QuicAppPendingARM64Baseline.lean),
[x86-64](../../lean/Models/QuicAppPendingX86_64Baseline.lean), and
[Linux RV64](../../lean/Models/QuicAppPendingRISCV64Baseline.lean).
Observations include instruction fetch and data addresses and widths. The
public input view contains the availability flag word and pending-work
metadata. It excludes packet keys, payload and the previous output word.

[The replay script](../../tests/verification/replay_app_pending.sh) rebuilds
the requirements from the corrected independent seal, compares all seven
linked leaf images to the Lean bytes, and runs fresh kernel checks.
The [ARM64 baseline proof](../../lean/Proofs/QuicAppPendingARM64Equal.lean)
proves equality for Linux, macOS and Windows. It links the fetched execution
to the independent reference, proves each observed memory access is in
scope, and shows that equal public inputs produce identical normalized
observations and charges. The [x86-64 baseline proof](../../lean/Proofs/QuicAppPendingX86_64Equal.lean)
proves the same baseline equality for Linux, macOS and Windows, including
stack consumption and exact access scope from both callers. The
[RV64 baseline proof](../../lean/Proofs/QuicAppPendingRISCV64Equal.lean) proves
the Linux equality by synchronizing real fetched retirements at every linked
offset. Its read grants use the invocation's fixed guest mapping. The proof
pairs loads by the public byte or word value authorized for that address
and width, then checks that both executions return through the original link.

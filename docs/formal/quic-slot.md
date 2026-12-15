# `quic_slot` baseline `equal`

The [Lean reference](../../lean/Reference/QuicSlot.lean) follows the pinned
asm-quic `0a93349` [handle requirements](../reference/node.md#function-quic_slot),
[internal state layout](../../include/state.inc) and `quic_layout`. The
connection and stream tables are internal to asm-quic. [ETHLIB at
`c8ebfeda`](https://github.com/ethereum/EthLib/tree/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic)
covers the wire, packet, protection and TLS operations.

The leaf receives four aligned u64 input words, an explicit read-only state
buffer and an exclusive aligned u64 output word. It returns status zero.
An eligible index is below the table count. Each such index identifies a full
aligned slot inside the caller's independently established state extent.
The generation comes from the first four bytes of the slot. A matching
generation permits the read of the four-byte in-use word. The leaf writes the
relative offset for a live match and zero in the other cases.

## Linked execution

The [shared expected statement](../../lean/Expected/QuicSlotBaseline.lean)
instantiates the baseline for each loaded program. The target proofs cover
[ARM64](../../lean/Proofs/QuicSlotARM64Baseline.lean) and
[x86-64](../../lean/Proofs/QuicSlotX86Baseline.lean) on Linux, Windows and
macOS, plus [Linux RV64GC](../../lean/Proofs/QuicSlotRVBaseline.lean).
Each complete execution follows one of four paths. The bounds are 19
retirements on ARM64 and RV64GC and 16 on x86-64, where the return address
uses eight bytes of stack. The other two targets use no callee stack.

The [binding checker](../../tests/verification/check_transport_leaves.py)
compares the image and instruction boundaries with the current linked
runner. It measures both wrappers from setup through continuation.
The [call proof](../../lean/Proofs/QuicSlotCall.lean) checks argument setup,
displacement under the loader slide and the frame restoration instructions.
Each ISA integration theorem uses the executed store and return to justify
the continuation. This establishes the lookup contract at these call sites.
The wrappers retain their own separate entry and return obligations.

## Entry and disclosure

The trusted caller supplies the declared table layout, aligned readable
words, a live state loan and an exclusive output word outside the wrapper frame.
The environment supplies the linked executable mapping and ordinary memory
with no races, callbacks, device effects or pending accesses. On RV64 the
stable RAM grant covers the scoped fetches, input mappings and translation
storage, including aliases. The output has a separate physical write grant.
The [RV64 audit](../../lean/Expected/QuicSlotRVAudit.lean) checks operands
in the pre-retirement registers alongside the actual Sail steps.

The caller makes locations, table offset, count, stride and handle public.
Only an in-range candidate exposes its generation. Only a matching
generation exposes its occupancy. The paired proof relates arbitrary other
header bytes and old output contents. It proves identical results, PCs,
access addresses, widths and costs for every timing model assigning a fixed
cost to each architectural observation, including the integer multiply.
This assumes operand-independent instruction latency. Preparation,
invocation timing and disclosure of the public result belong to the caller.
There are no calls, resource transfers or pending operations.

The [vectors](../../tests/runner/slot.c) cover both table layouts, empty and
full test tables, stale and high-bit handles, noncanonical nonzero occupancy,
output canaries and preservation of the input words and slot headers.

# Event validation

[`quic_check_event`](../reference/node.md#function-quic_check_event) validates one
portable event at the start of a byte range. The application defines this layout
locally. [The reference](../../lean/Reference/QuicCheckEvent.lean) checks the
declared size, the kind and its fields, using the address reference for datagram
and dial events. Malformed input returns status zero and writes zero. The helper
does not consume the event or validate subsequent events.

## Execution and access

The proof starts at the linked entry and follows fetched instructions through the
first return. The bound is 96 observations, including the nested checker. It
applies to every permitted byte count, including counts below the header size.
The caller supplies stable readable storage and an exclusive eight-byte result.
The stack footprint is 16 bytes plus the incoming return slot on x86-64.
The [baseline](../../lean/Expected/QuicCheckEventBaseline.lean) specifies the
loans, loaded bytes, stack and text separation, memory frame and ABI.

Both nested sites pass a 32-byte address within the declared event and forward
the result pointer. The proof establishes the address checker's entry conditions,
uses its fetched execution at the linked destination, and resumes at the actual
continuation. The checker binds the incoming setup from `quic_step`, the wrapper
image, both outgoing setups and continuations, and the checked callee image in
each executable. The caller remains responsible for providing a valid invocation.

## Observations and platform assumptions

Public inputs include buffer locations, room, the linked entry and return,
and the size, kind and length or code fields reached by validation. Equal public
inputs give equal instruction and data address traces. Address contents can
affect the result. They do not affect these traces. The timing claim covers
costs assigned to trace observations.

The platform supplies ordinary memory, permissions, executable mappings and the
loader slide. The RV64 model requires stable translation, instruction fetch and
ordinary word access for the declared regions. It checks the compressed and
standard instructions against the linked bytes. The direct
[Linux vectors](../../tests/runner/check_event.c) exercise boundary values,
malformed inputs and output guards on all three architectures.

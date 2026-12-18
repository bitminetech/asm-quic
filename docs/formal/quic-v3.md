# Reading three consecutive QUIC integers

[`quic_v3`](../reference/packets.md#function-quic_v3) reads three fields
at a packet-relative cursor. Its [reference](../../lean/Reference/QuicV3.lean)
threads each unread suffix into the next pinned ETHLIB decode. Each successful
decode advances by the width selected by the top two bits, even when a shorter
encoding would have sufficed. An absent or truncated field returns status 2.
Only the completed prefix may have been stored on that path. No output word
is usable by the caller unless the status is zero.

## Entry and machine model

The [shared statement](../../lean/Expected/QuicV3Baseline.lean) treats the
caller as responsible for the aligned pointers, accessible packet extent,
ordered offsets, ordinary stable input storage and exclusive output. The two
inputs can overlap. The caller protects the bounds, packet, return slot and
loaded executable regions from concurrent mutation and keeps the output
separate. The initial output words are arbitrary. There are no portable state
buffers, nested calls, retained resources, pending work, callbacks or OS effects.
The x86-64 stack contains the return address. The other targets use the link
register. No new frame is allocated.

The loader supplies the recorded slide and the bytes of the selected
[call site and function](../../lean/Expected/QuicV3Images.lean) through return.
The checked windows include eight preceding instructions, the call and the
following instruction at each of the four sites in `quic_frames`,
`quic_frame_ack` and `quic_frame_close`. This isolated proof assumes the caller establishes the ABI.
CI compares linked bytes, retirement boundaries, call destinations, setup and
continuation bytes and relocation ranges with the pinned registration. The
x86-64 instruction table relies on reviewed instruction transcriptions and
the pinned LLVM extraction tools. ARM64 decodes the loaded words and RV64
decodes the linked standard and compressed instructions, including the fetch
granules at the last return. RV64 requires stable ordinary Linux RAM, address
translation and platform controls, with contiguous, non-aliasing physical
output writes and a protected translation and input footprint.

## Proof and disclosure

The [loop argument](../../lean/Proofs/QuicV3Simulation.lean) counts down
three fields and at most seven tail bytes per field. A selector load requires
a remaining byte. All tail loads require the entire field to fit. The proof
relates the accumulator after each byte to [the decoded value](../../lean/Proofs/QuicV3Decode.lean)
and preserves earlier words across later stores. It accounts for at most
320 retired instructions. Twenty-four available bytes guarantee success.
The status and all successful output words are independent of old output.
All bytes outside the output and the ABI-preserved registers survive.
The ARM64 result also preserves the thread register, floating-point status
and unused register slot 31. On RV64, a store to the output preserves the
backing of every previously resident physical byte, including output bytes.

The caller classifies the addresses, bounds and reached width selectors as
public. These determine every retired PC, read and write address and width,
including on malformed input. The timing claim covers costs assigned to those
observations. Hardware effects beyond that model and disclosure by enclosing
protocol code remain external obligations.

The [direct Linux vectors](../../tests/runner/v3.c) check all 64 width
triples across eight cursor alignments, eight payload patterns and 26
available lengths. The [driver](../../tests/verification/check_v3_linux.sh)
links the actual assembly object for each ISA.

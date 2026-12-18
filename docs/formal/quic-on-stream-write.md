# quic_on_stream_write

The [stream handler](../reference/streams.md#function-quic_on_stream_write)
takes a checked event and exclusive access to the state arena. The caller
provides disjoint, aligned buffers with independent extents and keeps the
event stable. The [input conditions](../../lean/Requirements/QuicOnStreamWrite.lean)
allow failed lookups. A live slot must own distinct send and receive chains,
with its tail at the end of the send chain.

## Outcomes

The [reference](../../lean/Reference/QuicOnStreamWrite.lean) uses the
ETHLIB STREAM frame bound on the final offset and the local queue limit.
Unknown streams, FIN or reset requests and empty writes leave the arena
unchanged. Otherwise, an excessive final offset, insufficient queue
space or failed allocation triggers a local reset with code zero. The
reset path releases the owned chains. A successful allocation copies the
payload into a new chunk before publishing the link and advancing the
written offset. All paths return zero. The caller retains the event.

## Machine and binding

The [contract](../../lean/Expected/QuicOnStreamWriteMachine.lean) covers
all executions up to the first return. The caller supplies the ABI entry
state, code mapping, private stack and the ISA memory and execution grants
specified by each platform. The [linked windows](../../lean/Expected/QuicOnStreamWriteLinked.lean)
cover the dispatcher and the calls to stream lookup, heap allocation,
byte copy and local reset. The proofs derive the entry conditions for
each executed call and include its nested trace. The linked checks match
the actual code, destinations and continuation bytes to the corresponding
callee records from the same artifact.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicOnStreamWriteARM64Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicOnStreamWriteARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicOnStreamWriteX86Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicOnStreamWriteX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicOnStreamWriteRISCV64Machine.lean) | [linux_equal](../../lean/Proofs/QuicOnStreamWriteRISCV64Complete.lean) |

## Resources and disclosure

Reserve 208 bytes below the entry stack pointer on ARM64, 160 on x86-64
and 192 on RV64, including the nested cleanup frames. Protect the x86-64
return word separately. The RV64 fetch image includes two bytes after the
compressed return. The instruction bound is 1,800 plus seven times the
payload length and 2,424 times the combined chain length.

The trace exposes buffer placement, length, lookup decisions and, for
a live stream, FIN, reset and receive state, offsets, queue limit, chain
layout and allocator topology. The [public observation proof](../../lean/Proofs/QuicOnStreamWritePublic.lean)
derives the allocator choice and reset trace inputs from these values.
Payload contents remain private. Equal public inputs give identical
instruction and data address traces and equal costs for any additive
charge on those observations. The caller protects the arena, event and
retired stack. No external action or concurrent callback occurs.

The [direct vectors](../../tests/verification/quic_on_stream_write_vectors.c)
compare status, event and arena bytes in 2,520 cases per target. The
[Linux harness](../../tests/verification/check_on_stream_write_linux.sh)
exercises empty and occupied queues, stale handles, exhausted heaps and
both sides of the stream limit.

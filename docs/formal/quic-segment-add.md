# quic_segment_add

The [receive contract](../reference/streams.md#function-quic_segment_add)
takes an aligned request, a backing data buffer, a live state arena and an
outcome word. The caller has already clipped any delivered prefix. The
request gives the stream slot, start, exclusive stop and data skip.

## Reference

The [reference](../../lean/Reference/QuicSegmentAdd.lean) relates the range
bound to the pinned ETHLIB STREAM validity predicate. It uses the local
receive-list layout and buddy allocator to specify storage. The
[gap proof](../../lean/Proofs/QuicSegmentAddGaps.lean) identifies exactly
the bytes missing from the original chain. The implementation inserts each
gap in stream order. Each successful allocation stores a 24-byte header
and a copy of the corresponding input bytes. Existing buffered bytes and
live allocations survive insertion.

If the allocator returns zero, the operation stops and writes INTERNAL_ERROR
to the outcome word. Prior insertions remain visible. Successful completion
writes zero. Both outcomes return status zero.

## Machine statements

The [expected requirements](../../lean/Expected/QuicSegmentAddMachine.lean)
cover all permitted executions through the first return. The
[linked images](../../lean/Expected/QuicSegmentAddLinked.lean) include the
incoming call from `quic_on_stream_frame`, the call to `quic_heap_alloc`
and their continuations. The proof uses the checked allocator execution,
its read and write permissions and its trace for each allocation.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicSegmentAddARM64Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicSegmentAddARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicSegmentAddX86Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicSegmentAddX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicSegmentAddRISCV64Machine.lean) | [linux_equal](../../lean/Proofs/QuicSegmentAddRISCV64Complete.lean) |

## Resources and disclosure

The [contract](../../lean/Expected/QuicSegmentAddContract.lean) separates
the writable arena, outcome and stack from both inputs and executable code.
The peak stack including return addresses is 120 bytes on x86-64, 112 on
ARM64 and 128 on RV64.

For an initial list of N records and a request for L bytes, the step bound
is `1600 * (2*N + 3) + 8*L`. At most N+1 gaps need allocation. Each copied
byte takes six instructions. The [walk proof](../../lean/Proofs/QuicSegmentAddWalk.lean)
accounts for both remaining records and remaining gaps.

The [public inputs](../../lean/Expected/QuicSegmentAddPublic.lean) include
the request, node locations, buffered intervals and allocator metadata.
For equal buffer geometry and public inputs, the instruction and address
traces agree, including allocation and exhaustion. The
[synchronization proof](../../lean/Proofs/QuicSegmentAddSync.lean) does
not require equality of the stream payloads.

The [direct vectors](../../tests/verification/quic_segment_add_vectors.c)
exercise overlap, clipping, insertion order and allocation failure.

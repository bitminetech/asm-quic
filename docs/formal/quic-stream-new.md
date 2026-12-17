# quic_stream_new

The [stream requirements](../reference/streams.md#function-quic_stream_new)
and [Lean reference](../../lean/Reference/QuicStreamNew.lean) describe
allocation in the bounded stream table. The caller supplies a live
connection with a finite list of distinct live streams, an exclusive
aligned state arena and a separate 24-byte request. The caller enforces
the role, ID and stream-limit rules before invoking this helper.

The allocator chooses the first free slot. If no slot exists, the helper
returns `QUIC_BUFFER_TOO_SMALL` and preserves every state byte. Otherwise
it increments the slot generation modulo 2³², clears stale fields, sets
the owner and its generation, copies the ID and tag, initializes both
credit limits and records the old head. Its last state write publishes
the new head. The [ordering proof](../../lean/Proofs/QuicStreamNewOrder.lean)
accounts for the different store order on x86-64.

## Execution

The [contract](../../lean/Expected/QuicStreamNewContract.lean) covers
every execution through its first return. The [linked map](../../lean/Expected/QuicStreamNewLinked.lean)
binds calls from `quic_on_open_stream` and `quic_peer_stream`, including
their setup and continuation instructions. The proof checks the entry
conditions and instruction paths of `quic_alloc_slot`, `quic_conn_index`
and `quic_stream_index`. Each child requires its own matching proof on
the same linked artifact.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicStreamNewARM64Complete.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicStreamNewARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicStreamNewX86Complete.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicStreamNewX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicStreamNewRISCV64Complete.lean) | [linux_equal](../../lean/Proofs/QuicStreamNewRISCV64Complete.lean) |

## Resources and disclosure

Protect the request, state, code and stack across all calls. The writable
stack below the entry pointer spans 112 bytes on ARM64 and x86-64 and
128 bytes on RV64. The x86-64 caller also supplies a protected return
address. The RV64 code grant covers the final instruction fetch up to
and including the two following bytes. The instruction bound including
callees is 1,800 plus seven times the configured stream count.

The [public projection](../../lean/Expected/QuicStreamNewContract.lean)
uses buffer addresses and extent, table geometry, owner index, whether
the ID is pending, and the selected slot offset or exhaustion. Equal
projections give identical instruction and memory access traces. The
caller protects the tag, remaining ID information, credit limits,
generations and retired stack data.

The [direct vectors](../../tests/verification/quic_stream_new_vectors.c)
check the status, request and entire arena for all occupancy masks at
capacities zero through five, two owners, local and peer opens, and
ordinary and wrapping generations. The [Linux harness](../../tests/verification/check_stream_new_linux.sh)
runs all 504 cases per ISA.

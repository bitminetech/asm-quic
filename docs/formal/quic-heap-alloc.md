# quic_heap_alloc

The leaf accepts a state pointer, a pointer to a little-endian 64-bit requested
size, and a pointer to a writable little-endian 64-bit result. It returns status
zero. The result is a state-relative payload offset on success and zero when
the request is too large or no suitable free block exists. A request can use any
64-bit value. The leaf compares it with heap capacity minus the 16-byte header
before adding the header length.

The minimum block size is 64 bytes. Each allocated block starts with its 16-byte
header. The previous free-list link at offset 16 belongs to a block only while
that block is free. The leaf removes the first available head at or above the
requested order, clears its successor's previous link if present, and emits the
right-hand buddy at each split. The result includes the state-relative heap
start. The used counter updates modulo 2^64.

[QuicHeapAlloc.lean](../../lean/Reference/QuicHeapAlloc.lean) specifies selection
and ordered byte writes from the layout in [state.inc](../../include/state.inc).
It uses the pinned ETHLIB little-endian interface. The caller supplies an
accessible state extent independently of the heap metadata. The entry contract
requires the encoded heap start and block size to fit within that extent, with
disjoint leases for the text, request, result, and state. x86-64 additionally
leases the return slot. RV64 scope predicates restrict loads and stores to the
caller's virtual leases and tie each physical grant to the invocation and
current Sail machine.

The algorithm and expected interfaces use the original specification with
the current runner addresses, call bytes, and continuation bytes. The verifier
checks all eight incoming call sites from seven callers. It binds the eight
preceding instructions, the call and the continuation at each site.

[QuicHeapAllocARM64Baseline.lean](../../lean/Proofs/QuicHeapAllocARM64Baseline.lean)
exports `Quic.HeapAlloc.ARM64.linux_equal`, `macos_equal`, and `windows_equal`.
These theorems cover fetched execution through the return instruction on both
allocation and zero-result paths. They establish the reference byte result,
access bounds, register and memory frames, termination, and observation equality
for invocations with the same public key. The runtime key includes pointers,
request size, heap size and start, public free-list heads, and the selected
head's successor.

[QuicHeapAllocX86.lean](../../lean/Proofs/QuicHeapAllocX86.lean) and
[QuicHeapAllocRISCV64.lean](../../lean/Proofs/QuicHeapAllocRISCV64.lean)
prove the corresponding x86-64 and RV64 statements. The
[route proof](../../lean/Proofs/QuicHeapAllocRoute.lean) derives a bounded
sequence of allocation phases from the heap partition and public inputs.
Each ISA simulates those phases with fetched instructions, including the
successor update and all buddy splits. The
[simulation proof](../../lean/Proofs/QuicHeapAllocSimulation.lean) uses
first-return uniqueness to cover every execution and proves the byte result,
bounds, frames and observation properties.

The leaf images contain 232 bytes on ARM64 and RV64 and 226 bytes on x86-64.
[CI replay](../../tests/verification/ci_replay.py) extracts the expected image
and edges for each target, checks them against its linked runner, checks the
exact theorem statement and axiom set, and runs fresh kernel replay.
[Runtime vectors](../../tests/runner/heap_alloc_image_vectors.c) compare the
full state and guards in 79,715 cases per Linux ISA. They include sequential
requests, split and successor paths, and oversized sizes.

[QuicHeapAllocVectors.lean](../../tests/verification/QuicHeapAllocVectors.lean)
compared the reference against 496 independently exported oracle cases with
full initial and final states. The input file has SHA-256
`37093a3cf193f60bfc94d876fbdccdec710cc9065e22656e74aea7a7f33a1b7d`.

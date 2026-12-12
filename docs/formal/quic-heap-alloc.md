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

The frozen reference is commit `3d7f8416a0b1e5883c799c40826e376066ae6283`.
The independently sealed expected interfaces are commit
`92761568e72fd9ab65a1329588caabced54e58a8`. They fix the linked leaf images, eight
incoming call sites in seven callers, and all seven profile statements. The
linked assembly source is commit `499aa35b39ffde9db8b6a81348b0622026f526f0`.

[QuicHeapAllocARM64Baseline.lean](../../lean/Proofs/QuicHeapAllocARM64Baseline.lean)
exports `Quic.HeapAlloc.ARM64.linux_equal`, `macos_equal`, and `windows_equal`.
These theorems cover fetched execution through the return instruction on both
allocation and zero-result paths. They establish the reference byte result,
access bounds, register and memory frames, termination, and observation equality
for invocations with the same public key. The runtime key includes pointers,
request size, heap size and start, public free-list heads, and the selected
head's successor.

The leaf images contain 232 bytes on ARM64 and RV64 and 226 bytes on x86-64.
The linked-artifact audit records their exact bytes and call displacements.
Independent runtime vectors cover 79,715 cases per runnable profile on ARM64
Linux and macOS, x86-64 Linux, and RV64 Linux, including sequential requests,
split and successor paths, and oversized sizes. The vectors compare the full
state image and guards.

The ARM64 source replay in
[replay_heap_alloc_arm64_scoped.sh](../../tests/verification/replay_heap_alloc_arm64_scoped.sh)
checks the sealed inputs, rebuilds the proof layers with Lean 4.29.1 at trust
level zero, checks the exact theorem statements and their allowed axioms, and
runs `leanchecker --fresh`. It compares bytes from the registered ARM64 image
and direct call edges with the independent linked artifacts for the three
profiles. The independent ARM64 replay passed all of these checks.

[QuicHeapAllocVectors.lean](../../tests/verification/QuicHeapAllocVectors.lean)
compared the reference against 496 independently exported oracle cases with
full initial and final states. The input file has SHA-256
`37093a3cf193f60bfc94d876fbdccdec710cc9065e22656e74aea7a7f33a1b7d`.

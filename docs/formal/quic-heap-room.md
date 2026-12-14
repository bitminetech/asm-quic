# `quic_heap_room` baseline equality

The [reference](../../lean/Reference/QuicHeapRoom.lean) subtracts the
16-byte block header from the power of two represented by the allocator
order. The caller supplies an initialized order between 6 and 40 in a
readable four-byte region and a separate exclusive eight-byte result.
The [arithmetic proof](../../lean/Proofs/QuicHeapRoomCall.lean) bounds the
power and subtraction and connects their machine representation to
the natural-number expression. There is no capacity failure or allocation.

The [contract](../../lean/Expected/QuicHeapRoomContract.lean) fixes seven
retirements, independent of the previous output, with one order load and
one capacity store. The [ARM64](../../lean/Proofs/QuicHeapRoomARM64.lean)
and [RV64](../../lean/Proofs/QuicHeapRoomRV.lean) executions use no stack.
The [x86-64](../../lean/Proofs/QuicHeapRoomX86.lean) execution additionally
reads its eight-byte return slot. The environment supplies stable executable
mappings and ordinary RAM without aliases to writable storage or concurrent
modification. There are no callbacks, callee calls or pending effects.
The order, capacity, addresses and linkage are public. The caller controls
invocation timing and disclosure. Instruction timing assumes a fixed
retirement cost, including the variable shift, plus public access costs.

The [linked check](../../tests/verification/check_transport_leaves.py)
matches the setup, branch and full continuation in `quic_conn_new` and
checks the RV64 return fetch padding. The caller divides the byte capacity
by the 128-byte record size. The [vectors](../../tests/runner/heap_room_vectors.c)
cover every valid order with 256 distinct output initializations and
check preservation of the order and surrounding guards.

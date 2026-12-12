# Slot allocator development evidence

The [slot allocator requirements](../reference/node.md#function-quic_alloc_slot)
cover connection and stream tables. A caller passes the table borrow and
three aligned word pointers. Status 0 publishes the selected offset from
the table base. Status 1 reports insufficient slot capacity, including an
empty table, and leaves the table and offset word intact.

The [Lean reference](../../lean/Reference/QuicAllocSlot.lean) was frozen at
`7f282ccb23d34e59854d76c9c1da69dd6595e8e3`. It uses the pinned layout and
requirements from asm-quic `d42980514d3508c36aecca2a01b32d0af88a908c` and
the little-endian definitions from ETHLIB
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
The independent source archive
`trusted/alloc-slot-reference-7f282cc/source.tar` has SHA-256
`668819cbd832c08e07faffb6e07633d68dacfb32e4aa63b2d6bcb0efe50a724a`.

## Linked executable evidence

All seven runner profiles were built from
`da5cc230ad681b03a78f192e0b31d769a8e746d2`. The independent extraction
records both inbound edges, from `quic_conn_new` and `quic_stream_new`.
It found zero calls from the leaf.

| Artifact | SHA-256 |
| --- | --- |
| `trusted/artifacts-da5cc23/runners.json` | `eea5e9e735d7555553a0913c3d3c22a54196dbdac24da94fe868205e4789d81f` |
| `integration/quic-alloc-slot-linked-da5cc23.json` | `45372e53069d94ffec9c60d412c573cfcb4d80a02040d83a23cce682f3c7c1d4` |

| Profile family | Leaf bytes | SHA-256 |
| --- | ---: | --- |
| ARM64 Linux, macOS and Windows | 96 | `38e224a4e23f35f4e89ec40f5a41f33dc1106a8cc7b00011e09222110952216b` |
| x86-64 Linux, macOS and Windows | 78 | `147a244aa13d9b90e69abd6deb375d374c9073a1c7560407df2123d52e26c4b2` |
| RISC-V Linux | 100 | `f7d1e8f2f36d34e4b99d55616c57cb4a00f4fe6cad8588177826fbc65ef004d4` |

## Focused vectors

The [runtime fixture](../../tests/runner/alloc_slot.c) passed 1,524 cases
on each executed profile. It covers both slot sizes, each occupancy mask
through six slots and six generation patterns including wrap at
`0xffffffff`. Every case checks the status, output and table bytes
including surrounding canaries. The fixture's SHA-256 is
`c505d1c599ad69f8e6d6906e521d55b01f5904c2307e2befb2826dc83fd72922`.

The [Lean vector comparison](../../tests/runner/lean/QuicAllocSlotVectors.lean)
passed all 1,524 cases with Lean 4.29.1 against the same fixture logic.
The replay log `quic-alloc-slot-agent/reference-vectors.log` has SHA-256
`b49bed1a890278c304eebe794a3f2d1dc1507fead415d78cd940ea786582253f`.

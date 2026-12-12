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
on ARM64, x86-64 and RISC-V Linux and on ARM64 macOS. It covers both slot sizes, each occupancy mask
through six slots and six generation patterns including wrap at
`0xffffffff`. Every case checks the status, output and table bytes
including surrounding canaries. The fixture's SHA-256 is
`c505d1c599ad69f8e6d6906e521d55b01f5904c2307e2befb2826dc83fd72922`.

The [Lean vector comparison](../../tests/runner/lean/QuicAllocSlotVectors.lean)
passed all 1,524 cases with Lean 4.29.1 against the same fixture logic.
The replay log `quic-alloc-slot-agent/reference-vectors.log` has SHA-256
`b49bed1a890278c304eebe794a3f2d1dc1507fead415d78cd940ea786582253f`.

## ARM64 equivalence

The [ARM64 baseline proof](../../lean/Proofs/QuicAllocSlotARM64Baseline.lean)
establishes `Baseline.Equal` on Linux, macOS and Windows. The proof fetches
and decodes each instruction from the loaded leaf and executes it in the
ARM64 model. It proves completion with a bounded trace, status and byte
equivalence, rollback and the ABI frame from the loaded entry and memory
leases.

The candidate-independent [ARM64 requirements](../../lean/Expected/QuicAllocSlotARM64.lean)
were sealed at `78b3470195feb008b2952fd2b5222731a6c3c512` in
`trusted/alloc-slot-arm64-78b3470/source.tar`, SHA-256
`3ebe316a12d4cf7a3723327ceee35ca6d188a6c7fe7319abc89b99a7dd68e220`.

The [replay script](../../tests/verification/replay_alloc_slot_scoped.sh)
rebuilt this closure from source with Lean 4.29.1 at trust level 0. It
checked the three exact theorem statements and their axioms, ran
`leanchecker --fresh`, and compared all linked leaf bytes and incoming
call and continuation bytes against the independent receipt. Each proof
depends only on `propext`, `Quot.sound` and `Classical.choice`. The log
`quic-alloc-slot-agent/replay-arm64.log` has SHA-256
`b272275f5e5adf5ee51fd446d500d311e8bce07131d663210c6e2bc584d81756`.

## x86-64 equivalence

The [x86-64 baseline proof](../../lean/Proofs/QuicAllocSlotX86Baseline.lean)
establishes `Baseline.Equal` on Linux, macOS and Windows. It fetches
and decodes the loaded bytes, executes the decoded instructions in the x86
model and proves the return, memory effects, status and trace. The proof
includes the stack read and stack-pointer update on both return paths.

The candidate-independent [x86-64 requirements](../../lean/Expected/QuicAllocSlotX86.lean)
were sealed at `78b3470195feb008b2952fd2b5222731a6c3c512` in
`trusted/alloc-slot-x86-78b3470/source.tar`, SHA-256
`85dd58f450bd661b322f4fe4bc6fe09025a92614b7fb4389cc03330a2d36ad49`.

The replay with architecture argument `x86_64` verified the exact
statements, Lean axioms, fresh kernel checking and linked leaf, call and
continuation bytes for all three profiles. Each proof depends only on
`propext`, `Quot.sound` and `Classical.choice`. The log
`quic-alloc-slot-agent/replay-x86.log` has SHA-256
`1200a1ae4c995aed13163a30675d9e77fce77018792c8b18159ecb274c224085`.

## RISC-V equivalence

The [RISC-V baseline proof](../../lean/Proofs/QuicAllocSlotRISCV64Baseline.lean)
establishes `Baseline.Equal` for Linux. It proves first-free selection,
the wrapping generation update, the exact zero-fill and offset bytes,
full-table and empty-table rollback, preservation of the protected
register and memory frame, and a bounded trace with no external actions.

Every permitted site fetches its linked word through Sail and decodes
to the instruction proved for that site. The
[dispatch agreement](../../lean/Proofs/QuicAllocSlotRISCV64Fetch.lean)
checks all 25 offsets against Sail's complete dispatcher, then the proof
uses the corresponding pinned integer handlers. The successful fetch
and decode proofs cover all sites in the execution relation, including
both returns. The scoped dispatch keeps unused floating-point and
randomness primitives outside the equivalence theorem's axiom closure.

The caller supplies the four ABI argument registers, stack and return
address in the sparse Sail entry state. The loader and Linux runtime
supply stable executable mappings, ordinary user-RAM translation
and permissions, and the protected physical footprint. The model
requires a readable `mstatus` with MPRV clear, uses the active user
translation mode, and requires the physical bytes of each store to
be contiguous and free of virtual aliases. These premises describe
the admitted platform boundary. The allocator preserves the protected
state and performs the effective-address calculation and memory
instructions using Sail.

The candidate-independent [RISC-V requirements](../../lean/Expected/QuicAllocSlotRISCV64.lean)
were sealed at `c7357c9e65770512a20ec281f28ea15b403c8737` in
`trusted/alloc-slot-rv-c7357c9/source.tar`, SHA-256
`79387f07c1ced305c7bec24158b0e186c78a6483b2dab73ac5d25abb1a22f71c`.


The replay with architecture argument `riscv64` rebuilt the sealed
requirements and proof sources using Lean 4.29.1 at trust level 0. It
verified the exact theorem statement, ran `leanchecker --fresh`, and
checked the linked image, branch targets, both caller and continuation
byte sequences and absence of nested calls. The theorem depends only
on `propext`, `Quot.sound` and `Classical.choice`. The log
`quic-alloc-slot-agent/replay-riscv64.log` has SHA-256
`9fcf708384b94985f2504ea6b3de83590d3f17ba0ede21fb36bd229f4ba439a8`.

# Queued action allocation

The [reference](../../lean/Reference/QuicAction.lean) models the internal
ByteList append described by [the node contract](../reference/node.md#function-quic_action).
The [baseline](../../lean/Expected/QuicActionContract.lean) compares status,
every state and output byte, the memory frame, and each instruction's
fetch and data access. It requires an execution for every admitted input.

| Model | Expected statements | Registered proofs |
|---|---|---|
| [ARM64](../../lean/Expected/QuicActionARM64.lean) | LinuxExpected, MacosExpected, WindowsExpected | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicActionARM64Equal.lean) |
| [x86-64](../../lean/Expected/QuicActionX86_64.lean) | LinuxExpected, MacosExpected, WindowsExpected | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicActionX86_64Equal.lean) |
| [RV64](../../lean/Expected/QuicActionRISCV64.lean) | LinuxExpected | [linux_equal](../../lean/Proofs/QuicActionRISCV64Equal.lean) |

The trusted caller establishes independent aligned extents, the list header
and count invariants, a valid request, exclusive ownership of the writable
regions and the core ABI including the return address. The caller owns the
new record and must populate it before submission. The helper never submits
it or invokes another function. Caller rollback after a successful append
and external delivery remain enclosing obligations.

The RV64 entry requires the stack pointer and three argument registers to
be populated. The link register holds the continuation. Scratch registers
may start unpopulated, since the helper writes them before reading them.

The loader establishes [code and call identity](../../lean/Expected/QuicActionImages.lean)
and executable mappings throughout the call. The linked check binds all
thirteen direct calls per build, including their setup and continuation.
The RV64 fetch at offset 64 also binds two bytes of alignment padding.
The environment provides stable ordinary RAM. On RV64 this includes
translation and access grants across protected frames, contiguous physical
word stores without aliases and no changes to the backing translation
structures. On x86-64 the return slot is readable and separate from writes.

Addresses, list extent, count and requested size are public. Kind is
published only in the committed header. With insufficient space, at most
nine instructions execute and both writable regions remain unchanged.
Success uses at most 19 instructions plus four per eight-byte payload word.
The trace determines the modeled cost. No microarchitectural timing claim
or progress of the enclosing event loop is implied.

[Runtime vectors](../../tests/runner/action_vectors.c) exercise empty and
populated lists, short and exact space, arbitrary prior bytes, and guard words.

# Removing QUIC header protection

The `equal` claim for `quic_unprotect` relates each linked wrapper to the
[packet reference](../../lean/Reference/QuicUnprotect.lean). The
[shared requirements](../../lean/Expected/QuicUnprotectRegistered.lean)
instantiate the core baseline. Target statements cover Linux, Windows and
macOS on [x86-64](../../lean/Expected/QuicUnprotectX86_64Registered.lean) and
[ARM64](../../lean/Expected/QuicUnprotectARM64Registered.lean), and Linux on
[RISC-V](../../lean/Expected/QuicUnprotectRISCV64Registered.lean).

## Entry and ownership

The external caller establishes the [argument and ABI conditions](../reference/packet-protection.md#function-quic_unprotect).
The platform supplies the linked image under a uniform load slide, executable
code, a valid return path, ordinary memory and the
[AES execution grants](quic-hp-mask.md). On Linux RV64 this includes the
Sail user-mode translation, fetch, register and ordinary RAM grants,
a nonaliasing physical mapping for writes and contiguous bytes within
each granted access. The core makes no callback. Concurrent calls may
share immutable data and code while keeping each writable region exclusive.
No asynchronous writer or pending operation may access the owned regions.

The stack reservations include nested calls. The x86-64 reservation covers
1728 bytes below the incoming stack pointer and the eight-byte return word.
Entry RSP is 8 modulo 16. ARM64 and RV64 require a 16-byte aligned stack
with 1728 and 1824 bytes available respectively. The stack and workspace
may hold private intermediate values after return. Their owner must prevent
disclosure on reuse. The sample and mask occupy bytes 3368 through 3399 of
the workspace. Each entry condition is an external obligation until a caller
proof establishes it.

## Execution and disclosure

Both unsigned guards precede packet access. The reference uses natural
addition for the test that the offset plus 20 fits. The two rejection paths
return 3 with all memory outside the stack unchanged. The success path
copies 16 bytes starting four bytes beyond the offset, using the aligned
copy routine or an ISA-specific unaligned path. The header protection
routine computes a 16-byte AES block using the key at byte 32. The wrapper
stages the original first byte, four packet bytes and the width derived
from the first byte and mask. The masking leaf reads these words and the
mask. The wrapper writes the four-byte window before the first byte, so
the first-byte result wins at offset zero. The status is zero and all
packet bytes agree with the reference, including inactive window bytes.

The paired proofs compare executions at one code base with the same
public pointers, lengths, offset, stack position and return address.
RV64 also fixes the mapping. Packet and key contents, old scratch and
uninitialized stack data may differ. The proofs compare wrapper events,
nested traces and the choice of copy path, including instruction positions
and data addresses. The bound of 4,000,500 counts the observed instructions
across these paths, including the AES budget. Timing is any price function
of this trace under the pinned ISA and AES timing assumptions. Physical
leakage, speculation and caller scheduling are outside that model. The
caller controls invocation timing and disclosure of the returned packet.
Removing protection alone gives no authenticity guarantee.

## Build checks

The [linked checker](../../tests/verification/check_unprotect_linked.py)
compares both incoming call windows, instruction starts, wrapper bytes
and all three outgoing call windows with the linked runner. It requires
matching `equal` records for the copy, header protection and masking
routines on the same target, commit and artifact. The loader and
disassembler assumptions in the [AES dependency inventory](../models/aes-ctr-dependency.md)
also apply. The [Lean vectors](../../tests/verification/QuicUnprotectReferenceVectors.lean)
exercise 660 cases at eight layouts per target. The Linux harness compares
the status and all 3840 arena bytes against the expected data. It runs
the portable linked text on x86-64 directly and on ARM64 and RV64 through
QEMU. This checks the Windows and macOS text slices without exercising
their native loaders.

The buffer witnesses include offset zero, aligned and unaligned sources,
both rejection guards and a maximal unsigned offset. They establish
satisfiable argument geometry. Complete operating-system and machine grants
remain assumptions. Independent review of the expected semantic closure
and fresh kernel replay are separate requirements for a checked build.

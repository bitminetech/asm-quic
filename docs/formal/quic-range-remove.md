# Range removal development evidence

The [range-removal contract](../reference/recovery.md#function-quic_range_remove)
defines an explicit 8-byte index input, an exclusive portable state borrow,
status 0 on success, and status 2 with byte-for-byte rollback on rejection.
The caller passes a distinct word from its frame. Packet numbers can be
private. The index and active count are public.

## Reference

The local reference follows the received-packet bookkeeping in RFC 9002
Appendix A.2 and the repository's fixed array layout. The pinned ETHLIB
`EthLib.Networking.Quic.Frame.AckRange` at
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` stores the wire gap and
length. This helper works on absolute inclusive endpoint pairs and mutates the
receive space. Its local reference specifies stable removal and preserves the
vacated slot, pre-existing unused slots, and the rest of the state.
[RFC 9002 Appendix A.2](https://www.rfc-editor.org/rfc/rfc9002#appendix-A.2)

`Quic.RangeRemove.loop_refines_reference` proves the abstract byte loop implements
the byte-level reference for every count, index, and prior memory. Companion
lemmas establish the active source bounds and ordering, safe copy intervals,
and the 11-copy bound.

## Linked artifacts

The exact assembly revision is `702a7588275cc085b0b5afc82cecc13836cf6c98`.
The independent development-runner manifest has SHA-256
`7b3f8aef52ef75169cc26c2ec7725d724daecab3d266fff0f18ef7b36bda9658`.
The linked check compared the three sealed leaf images against all seven
runners, checked the decoded instruction offsets and internal branches, and
validated the direct call from `quic_recv_pn` and its continuation. The
protected bytes have a unique non-writable executable mapping and no
overlapping relocation in those files.

| Runner | Entry | Call site |
| --- | --- | --- |
| Linux ARM64 | `0x24edd0` | `0x24ecbc` |
| Linux RISC-V | `0x53c70` | `0x53b80` |
| Linux x86-64 | `0x23f0c0` | `0x23efe3` |
| macOS ARM64 | `0x10000faf0` | `0x10000f9dc` |
| macOS x86-64 | `0x100010790` | `0x1000106b3` |
| Windows ARM64 | `0x1400189e0` | `0x1400188cc` |
| Windows x86-64 | `0x14001aa80` | `0x14001a9a3` |

The linked report SHA-256 is
`54e55ed2bcafc6e5c0d18a4fe2af8f004c674e0f0c2e97080e0231cc4cd2e369`.
Replay with [check_range_remove_linked.py](../../tests/verification/check_range_remove_linked.py)
and the independent manifest, leaf images, and LLVM decoder.

## ARM64 fetched-call proof

- `Quic.RangeRemove.ARM64.entry` proves fetched validation for every
  unsigned count and index. It reaches the loop head for valid inputs and
  returns status 2 with the entire memory unchanged on both rejection paths.
- `Quic.RangeRemove.ARM64.iteration` proves ten fetched steps for a range
  copy, from the public next-index test through the back edge. It proves
  both endpoint loads and both destination stores.
- `Quic.RangeRemove.ARM64.exit` proves seven fetched steps at the public
  loop exit. It establishes the exact count store and status 0.
- `Quic.RangeRemove.ARM64.call` composes the entry, loop, and exit. It proves
  the reference status, word-level memory result, link-register return,
  stack and registers X8–X30, and a bound of 124 retired instructions.
- `Quic.RangeRemove.ARM64.byte_bridge` connects the word-level memory
  result to the independent byte reference for every byte address under
  the nonwrapping 496-byte extent assumption.
- The ARM64 model's exported bytes matched the independent 92-byte ARM64
  leaf image used in the three ARM64 linked checks.
- The observed-trace theorem proves equal retired instruction addresses
  and virtual load and store addresses when public inputs agree.
- The reference and all ten ARM64 theorems passed exact statement,
  declaration-provider, allowed-axiom, and `leanchecker` checks in three
  fresh scoped builds with Lean 4.29.1. Each axiom closure was
  `propext`, `Quot.sound`, and `Classical.choice`. The independent source
  closure has SHA-256
  `f90291ee58bd905e5945898f9db45a79892b4ad7185619ffd121ea6c63f61b2d`.
  [Scoped replay](../../tests/verification/replay_range_remove_scoped.sh)

The ARM64 claims require a loaded executable image and modeled stable
memory permissions. The caller must supply aligned, valid and disjoint
buffers with a nonwrapping state extent. The full architecture-standard
baseline checks remain open. The `equal` cells stay empty.

## x86-64 fetched-call proof

- `Quic.RangeRemove.X86_64.entry` proves the fetched count and index checks
  and return status 2 with byte-for-byte rollback on both rejection paths.
- `Quic.RangeRemove.X86_64.iteration` proves one twelve-instruction
  range copy and the loop back edge. The high endpoint load observes the
  memory after the low endpoint store.
- `Quic.RangeRemove.X86_64.exit` proves the seven-instruction success path.
  The returned instruction pointer comes from the untouched stack word.
- `Quic.RangeRemove.X86_64.call` composes those paths and proves the
  reference status, RAM update, return and stack adjustment, ABIs' shared
  saved registers, and a bound of 146 retired instructions.
- `Quic.RangeRemove.X86_64.byte_bridge` proves agreement with the
  independent byte reference under the same nonwrapping extent as ARM64.
  It also proves the prior low endpoint store leaves the high endpoint
  source word untouched.
- The exported 77-byte model image matched the independently extracted
  x86-64 leaf used in the three x86-64 linked checks.
- The observed-trace theorem proves equal retired instruction addresses
  and virtual load and store addresses when public inputs agree. It
  includes the return instruction’s read of the saved stack word.
- Three fresh Lean 4.29.1 builds passed statement, declaration provider,
  permitted axioms and `leanchecker` checks for the reference and
  all ten x86-64 theorems. Each axiom closure was `propext`,
  `Quot.sound` and `Classical.choice`. The independent closure has
  SHA-256 `21a25675e35836a54e35415288ca0055feb7a6755fdd85894b3b373dd1f72f8b`.
  [Scoped replay](../../tests/verification/replay_range_remove_x86.sh)

The x86-64 fetch proof assumes a loaded image and canonical loop, exit,
rejection and return addresses. The state writes need to stay disjoint
from executable bytes and the saved stack return address.

## RISC-V fetched-call proof

The 22 linked instructions partition the 64-byte image. Actual mapped
Sail fetch and decode agree at every site. The compressed instructions
at offsets 60 and 62 use the final four and final two bytes respectively.

The call proof composes the fetched loads, stores and branches. It
establishes return through x1, preserved ABI state, status 0 or 2,
rejected-call rollback and a bound of 122 retired instructions. The
byte bridge proves agreement with the independent byte reference for
every physical RAM byte under the nonwrapping 496-byte extent
assumption. The observed-trace theorem gives identical retired PCs and
virtual data addresses for calls with the same public inputs, even
when their private endpoints differ.

Three fresh Lean 4.29.1 builds passed the declaration-provider,
statement, allowed-axiom, linked image and kernel replay checks. The
independently sealed source closure has SHA-256
`caf8cd12bcf13129d11610247509b51cfaa38aee6b2fefad2532be95957f198f`.
The partition theorem has no axioms. The fetch extent theorem uses
`propext` and `Quot.sound`. The remaining audited theorems also use
`Classical.choice`.
[Scoped replay](../../tests/verification/replay_range_remove_rv64.sh)

## Runtime

The focused cases compare the whole state and the input word against an
independent C expectation for every count and index in 0 through 12, plus
oversized count and maximum-value count/index cases. They use both
zero-filled and nonzero trailers and exercise the caller's range-join case.
[Focused vectors](../../tests/runner/range_remove.c)

The focused tests, integrated vectors and scenarios, and the two-round shell
loop passed on Linux x86-64, Linux ARM64 and RISC-V via QEMU, and native macOS
ARM64. The focused native object was linked after globalizing the two local
test entry symbols. Windows and macOS x86-64 were checked at the linked
artifact boundary.

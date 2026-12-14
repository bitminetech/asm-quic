# `quic_stream_at` linked development proof

The [reference](../../lean/Reference/QuicStreamAt.lean) follows the
[function requirement](../reference/node.md#function-quic_stream_at),
`include/state.inc` and `quic_layout` at asm-quic
`f19845166a85587fe76f3a3781538747f54ebcdc`. The inner helper reads the
table offset and index as separate little-endian u64 words, then writes
`table + 352 * index` as an aligned u64. It returns status zero. Its
ABI follows Section 6 of asm-standard
`0db3e07f58a9ba89c5b6a46925b179de265ee7e8`.

| ISA | Profiles | Expected | Proof |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicStreamAtX86.lean) | [Proof](../../lean/Proofs/QuicStreamAtX86.lean) |
| ARM64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicStreamAtARM64.lean) | [Proof](../../lean/Proofs/QuicStreamAtARM64.lean) |
| RV64GC | Linux | [Expected](../../lean/Expected/QuicStreamAtRV.lean) | [Proof](../../lean/Proofs/QuicStreamAtRV.lean) |

## Entry and runtime premises

- The stream-table offset is at state byte 928. The reference uses
  `1480 + 2520 * connectionCount`, with 1 through 65535 connection slots
  and at most 1048576 stream slots. The supplied index is below the
  stream-slot count. The table ends at or before the heap and both fit
  inside a non-wrapping, aligned state extent. The layout proof bounds
  all 352 bytes at the resulting address, including the last slot.
- The caller lends the three aligned eight-byte regions until return.
  The output is exclusive and disjoint from the state, the index, the
  leaf, the selected call and its continuation. On x86-64 it is also
  separate from the return slot. x86-64 entry has clear DF, RSP equal
  to 8 modulo 16 and a canonical continuation in the readable stack
  word. The other ISAs have a 16-byte aligned stack and use LR or ra.
- ELF uses fixed coordinates. PE and Mach-O use a common non-wrapping,
  page-aligned image slide. The loader and caller establish that the
  stated instruction bytes and stack or link register are present.
  RV64GC uses the pinned user-mode Sail feature configuration and
  ordinary, stable RAM translation. The writable physical word is
  separate from the read and executable footprint and its translation
  structures.
- The proof covers eight fetched retirements for each ISA. The return
  reads eight stack bytes on x86-64. The return uses LR or ra on the
  other ISAs. The leaf preserves all memory outside the output word,
  nonvolatile registers and modeled ambient control state. It writes
  the whole result independent of the output's previous contents and
  has no fallible path within its accepted domain.

## Caller boundary and public observations

The linked registrations contain four incoming calls per profile from `quic_conn_free`,
`quic_stream_free`, `quic_app_frames` and `quic_conn_tell`.
The scoped continuation proof decodes each real direct displacement,
proves it survives the slide and decodes both post-return instructions.
At every site it shows that the stack loading instruction addresses the
borrowed output word and that the next instruction adds the preserved
state base. This proof assumes the caller's word read at the returned
output address, with the eight result bytes supplied by the leaf proof.
The continuation theorem stops when the two instructions have produced
the slot address. The enclosing callers supply the traversal invariants
and permissions for subsequent dereferences.

The core ABI arguments' addresses, code addresses, stack and
continuation are public. Values of the table offset and index are private
and the result word and zero status are disclosures. The modeled trace
includes retired PCs, fetch granules and the width and address of each
data access. Each fetch, data access and retirement has one timed
observation. Timing equality assumes the same public history and
value-independent costs for those events.

## Linked development evidence

The [binding checker](../../tests/verification/check_stream_at_linked.py)
reads the images and call/continuation registrations from Lean's
candidate-free Expected objects. It checks the sealed runner digest,
native format and ISA, file-backed RX mappings, relocation and writable
page separation, decoded leaf boundaries and all incoming direct edges.
The seven linked runners come from assembly revision
`419a7b11dfab5f26091d9955cf84bbec0fceb70b`. The runner manifest SHA-256
is `f474b469eeb6a3f88910946f50eaf3af818e2767f5a6a331d76b47ddb45d03d2`.
The binding report SHA-256 is
`8c409e2f4f0b8982e305f349b79a35d0bf387ba1d578515f95ab5f9d521fd6b3`.

The candidate-free Expected sources are from
`7ee50541f31d8841623aa6d57f468fe261f5a310`. The independently frozen
archive SHA-256 is
`764a6ef3223c5ac461c341814ec9b52e54b2187725c9b4896feaacb2a7d09b66`.
Lean 4.29.1 matched all seven `equal` theorems against the sealed Expected
types. The axiom audit reported `propext`, `Quot.sound` and
`Classical.choice`. Fresh kernel replay completed for each ISA.

| Replay | Log SHA-256 |
|---|---|
| x86-64 | `916f24e208d1fefe28a61eb61d2578b439059eed58111591c91d1fcc4e926791` |
| ARM64 | `d82a9493f14588ec62fdd08dadc8f65123d2acae7cef8ce6da846eb88a09d79c` |
| RV64GC | `f1566287c183826af43cbc6bb0ae9aa5f32a7e4890ea710a9fc023b69bb1c4a9` |

The integrated vector and loop suites passed on Linux x86-64,
Linux ARM64 and Linux RV64GC, and native macOS ARM64. The Windows and
macOS x86-64 artifacts have linked evidence. The official CI
registration is open.

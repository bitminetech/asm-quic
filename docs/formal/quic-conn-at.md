# `quic_conn_at` linked development proof

The [Lean reference](../../lean/Reference/QuicConnAt.lean) follows the
[function requirements](../reference/node.md#function-quic_conn_at),
`include/state.inc` and `quic_layout` at asm-quic
`23d999aceacfc0d6d6d06238e3efeec0367986a9`. The leaf reads the
table offset and index as little-endian u64 words, writes the aligned
u64 result `table_offset + 2520 * index` and returns status zero.
Its pointer arguments and status follow Section 6 of asm-standard
`0db3e07f58a9ba89c5b6a46925b179de265ee7e8`.

| ISA | Profiles | Expected | Proof |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicConnAtX86.lean) | [Proof](../../lean/Proofs/QuicConnAtX86.lean) |
| ARM64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicConnAtARM64.lean) | [Proof](../../lean/Proofs/QuicConnAtARM64.lean) |
| RV64GC | Linux | [Expected](../../lean/Expected/QuicConnAtRV.lean) | [Proof](../../lean/Proofs/QuicConnAtRV.lean) |

## Entry and execution

- State byte 912 holds the connection table offset, 1480. The table has
  1 through 65535 slots, and the supplied index is below that count.
  The stream table begins immediately after the connection table in a
  non-wrapping, aligned state extent. The layout proof bounds all 2520
  bytes at the computed address, including the last permitted slot.
- The caller lends the two aligned input words and the aligned output word
  until return. It supplies the output exclusively and disjoint from the
  state, inputs, leaf, selected call and continuation. On x86-64 the output
  is also separate from the return slot. x86-64 entry has clear DF and
  RSP equal to 8 modulo 16, with a canonical continuation in the readable
  stack word. ARM64 and RV64GC have a 16-byte aligned stack and return via
  LR or ra.
- ELF uses fixed coordinates. PE and Mach-O use a shared non-wrapping,
  page-aligned image slide. The loader and caller establish the stated
  code bytes, permissions and return address. RV64GC uses the pinned
  user-mode Sail feature configuration and stable ordinary RAM translation.
  The output's physical word is disjoint from the read and executable
  footprint and its translation structures.
- The fetched runs retire six x86-64, eight ARM64 and nine RV64GC
  instructions. The RV64GC aligned fetch of the compressed return includes
  two linked padding bytes. The leaf writes the complete result independent
  of the old output, preserves memory outside the output word and retains
  nonvolatile registers and modeled ambient control state.

## Linked caller boundary

Each profile links four direct calls from `quic_conn_find`,
`quic_conn_find_odcid`, `quic_stream_free` and `quic_connections`.
The integration clause in `Baseline.Equal` decodes each direct displacement,
proves the target under the image slide and decodes both instructions after
return. The load addresses the borrowed output word and the next instruction
adds the preserved state base. Given the word read supplied by the leaf's
eight result bytes, the continuation theorem produces the slot address and
bounds the full slot. Enclosing callers provide traversal invariants and
permissions for subsequent dereferences.

Operand addresses, code addresses, stack and continuation are public.
The two input values are private. The disclosed values are the result word
and zero status. The modeled trace covers retired PCs, fetch granules and
each data access's width and address. Timing equality assumes the same
public history and value-independent costs for those events.

## Linked development evidence

The [binding checker](../../tests/verification/check_conn_at_linked.py)
checks the sealed runner digest, native format and ISA, file-backed
execution mappings, relocation and writable-page separation, decoded leaf
boundaries and every incoming direct edge. The seven runner artifacts use
assembly revision `23d999aceacfc0d6d6d06238e3efeec0367986a9`. The manifest
SHA-256 is `d84c0607eef8402100400e0bbbc77615dd1842a07a9274e6b3f567808291e264`.
The binding report SHA-256 is
`d1ddc285641bfb80c2460400d868e44b2def22125f809f1e3c4aaa929c9e72e1`.

The independently frozen Expected archive comes from
`6fc93948620ee4c66463b5018ad7180a1de5dd10` and has SHA-256
`ad8df310767bb4a9262bc7c3e159dc8a1f28ba4b59dbf803c74c593f01ce93a1`.
Lean 4.29.1 matched all seven theorems against the sealed Expected types.
The axiom audit reported `propext`, `Quot.sound` and `Classical.choice`.
Fresh kernel replay passed for each ISA.

| Replay | Log SHA-256 |
|---|---|
| x86-64 | `6e36b0860737ba53d679422230df55bc2ce31d2ba46ac718e2928e9a983ec79c` |
| ARM64 | `60b922cb849fb9c51d1709b764933ac9ecfafaeff7d85af703d023d19d6f5829` |
| RV64GC | `4a026dfec75a2529b908f6501a6014022c49aae60e0da5396998cd7c3cf4f7e3` |

The integrated vectors and two loop rounds passed on Linux x86-64,
Linux ARM64 and Linux RV64GC, and native macOS ARM64. The Linux ARM64 and
RV64GC runs used QEMU user mode. The Windows and macOS x86-64 artifacts
have linked evidence. Official CI registration is pending.

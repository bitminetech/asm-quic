# `quic_handle` linked development proof

The [reference](../../lean/Reference/QuicHandle.lean) packs the slot index
into bits 0–31 and the recorded generation into bits 32–63. The layout
comes from `docs/reference/node.md`, `include/state.inc` and
`quic_layout` at asm-quic `b1860084`. The [pinned ETHLIB QUIC
modules](https://github.com/ethereum/EthLib/tree/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic)
cover the QUIC protocol. The slot tables and handles belong to asm-quic.

| ISA | Profiles | Expected | Proof |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [Statement](../../lean/Expected/QuicHandleX86.lean) | [Equality proofs](../../lean/Proofs/QuicHandleX86.lean) |
| ARM64 | Linux, Windows, macOS | [Statement](../../lean/Expected/QuicHandleARM64.lean) | [Equality proofs](../../lean/Proofs/QuicHandleARM64.lean) |
| RV64GC | Linux | [Statement](../../lean/Expected/QuicHandleRV.lean) | [Equality proofs](../../lean/Proofs/QuicHandleRV.lean) |

## Entry and execution

- The caller supplies a valid QUIC state and aligned u64 table, stride,
  slot and output words. Both offsets are relative to the state base.
- The state contains the connection-table offset at byte 912 and the
  stream-table offset at byte 928. Generation occupies the first four
  bytes of every slot.
- The fixed stride is 2520 bytes for connections and 352 bytes for
  streams. Connection indices are at most 65534 and stream indices are
  at most 1048575.
- The [arithmetic proof](../../lean/Proofs/QuicHandleArithmetic.lean)
  proves both reciprocal factors recover the exact quotient. It proves
  that packing retains all 32 bits of the generation, including zero and
  the largest unsigned generation.
- The selected stride and the addresses are public. The model records
  the actual retired instruction sequence and the read and write
  addresses and widths. The timing clause compares value-independent
  costs for those public events.
- The leaf reads the table word, the slot word, the stride word and the
  generation field. Its sole write is the output word. x86-64 also
  reads the stack return word.
- The loader establishes the registered executable bytes at the image
  coordinates. ELF uses the linked coordinates. PE and Mach-O use a
  shared page-aligned slide. RV64GC uses the pinned user-mode Sail
  configuration and ordinary RAM mapping. Its output physical word
  is disjoint from the mapped inputs, code and translation structures.

## Current linked caller

The only direct call now comes from `quic_stream_handle`. The registration
checks the wrapper setup, the call to this leaf and the first instruction
after return. The wrapper forwards the output pointer. The leaf proof starts
at entry and allows arbitrary valid argument locations for either table.
The enclosing caller establishes the input layout and ownership.

## Historical development evidence

- Assembly revision `3821a26489aae3d1c7f606771c0d1ef12811d69a`.
- Seven-runner manifest SHA-256
  `e2f176ca0436c822ea5b718e22f04e03b309c81e75538da495787795029ebad9`.
- Linked binding report SHA-256
  `6ea244888a0d468f615611efd440afaa8bb6485f1c117a09a81ee03f5a4fdfed`.
- Independent reference archive SHA-256
  `902e65d93e83cd8713ebb1d1094e485bd4d5d2502f0de02bcd86f822e6e0c7c1`.
- Independent statement archive at `53fca6a2` SHA-256
  `fa10ed353cddb7ce3d7a76195f93342f64c3c09b478f684417b0a7377b48d823`.

The linked checker bound the exact leaf image and both direct incoming
calls from `quic_conn_handle` and `quic_stream_handle` across all seven
runners. The caller setup and output-load bytes are part of the entry
registration. The callable leaf proof starts at the handle entry.

The focused runtime checks executed 80 cases per target on Linux x86-64,
Linux ARM64, Linux RV64GC and native macOS ARM64. Inputs include the
largest valid index for either table and generations spanning zero
through `UINT32_MAX`. Output sentinels and the full runner and shell
suites passed on the same four targets.

The independent statement checks matched all seven candidate theorems.
Their transitive axioms are `propext`, `Quot.sound` and
`Classical.choice`. Lean 4.29.1 replayed the three proof modules in
fresh kernels.

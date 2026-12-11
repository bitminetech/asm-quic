# `quic_conn_index` linked development proof

The [Lean reference](../../lean/Reference/QuicConnIndex.lean) defines the
inverse of the [connection-at reference](../../lean/Reference/QuicConnAt.lean)
on the documented connection table layout. The layout comes from asm-quic
`d37cbeb`, `include/state.inc`, `quic_layout` and the
[connection index requirements](../reference/node.md#function-quic_conn_index).
[ETHLIB at c8ebfeda](https://github.com/ethereum/EthLib/tree/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic)
covers QUIC wire, packet, key, protection and TLS operations. The connection
table is internal to asm-quic.

| ISA | Profiles | Expected | Proof |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicConnIndexX86.lean) | [Proof](../../lean/Proofs/QuicConnIndexX86.lean) |
| ARM64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicConnIndexARM64.lean) | [Proof](../../lean/Proofs/QuicConnIndexARM64.lean) |
| RV64GC | Linux | [Expected](../../lean/Expected/QuicConnIndexRV.lean) | [Proof](../../lean/Proofs/QuicConnIndexRV.lean) |

## Entry and execution

- State byte 912 holds the aligned table offset of 1480. The slot offset
  identifies the beginning of an existing slot in a non-wrapping state extent.
  The table has 1 through 65535 slots of 2520 bytes.
- The caller lends two aligned u64 input words and an exclusive aligned u64
  output word until return. The output is disjoint from state, both inputs,
  code and the x86-64 return word. The x86-64 entry has clear DF and an
  aligned, readable return word with a canonical continuation. ARM64 and
  RV64GC have 16-byte aligned stacks and return through LR or ra.
- ELF uses fixed coordinates. PE and Mach-O use a shared non-wrapping,
  page-aligned image slide. The loader and caller establish the bytes,
  permissions and return address. RV64GC additionally uses the pinned
  user-mode Sail feature configuration and stable ordinary RAM translation.
  Its output physical word is disjoint from code, mapped reads and their
  translation structures.
- The [arithmetic proof](../../lean/Proofs/QuicConnIndexArithmetic.lean)
  bounds the product without overflow. For a slot at index `i`, the
  product is `i * (2^28 + 2504)` and the extra term is below `2^28`.
  The right shift produces the inverse of the position calculation.
- The fetched runs retire seven x86-64, ten ARM64 and ten RV64GC
  instructions. RV64GC's terminal aligned fetch includes two linked
  padding bytes. The routine writes all eight output bytes, preserves the
  rest of memory and returns zero with the specified register and control
  state preserved.

## Linked caller boundary

The two direct callers are `quic_conn_new` and `quic_stream_new`.
Their preparation calculates the state-relative slot offset and passes
the table metadata pointer and two separate caller-frame words. The
[linked checker](../../tests/verification/check_conn_index_linked.py)
compares the preparation, call and continuation encodings with the
registered bytes. The [integration proof](../../lean/Proofs/QuicConnIndexCall.lean)
checks the direct displacement under the image slide and the two
instructions that read the output word and store its value in the caller's
connection ID or stream record. The resulting index fits both destination
widths. The enclosing callers establish the layout and memory permissions.

The architectural trace covers retired PCs, fetch granules and the address
and width of each data access. The input values affect the result word.
The timing clause is for value-independent costs of the modeled events at
the same public addresses.

## Linked development evidence

The seven runner artifacts use assembly revision
`31854f43f9170d1ae07c68f37d91504bd5e7d38a`. The manifest SHA-256 is
`cef31848291ec7330f1ee1e53597ef909466cb09fa94fbff49838a2fbf64c8a6`.
The checker verifies each artifact digest, native format and ISA,
file-backed execution mappings, relocation and writable-page separation,
leaf instruction boundaries and both incoming direct edges. The resulting
binding report SHA-256 is
`e1e6861934e43513e8c1a7ae69dced4154bae1d8d418805374da138735c882dc`.

The independently sealed statement sources come from
`d0a863c2054e6ac355da63391ab5dbc1bf0d2f13` and have archive SHA-256
`e01a2210a40629fbeca7414a9fb3d33570fc4d85a5336394d8fcfd1d9715803c`.
Lean 4.29.1 matched each profile against those statements. The axiom audit
reported `propext`, `Quot.sound` and `Classical.choice`.

| Fresh kernel replay | Log SHA-256 |
|---|---|
| x86-64 | `a59c6ac1355d751fdaad2cc42dfe5bee82f8094c89e66926c24c068d5fca424b` |
| ARM64 | `6bc2a9cd44a58d05abd6f9ff1793d0fdc30c7e02b3b83b6218dcbe91586ef16a` |
| RV64GC | `7c52954b01ada930870b9108d2aed997674d22f38758bd27aa5432712325f1eb` |

The [reference vectors](../../tests/runner/lean/QuicConnIndexVectors.lean)
cover the first two slots and the last slot of the largest table.
The integrated vectors and loop rounds passed on native Linux x86-64
and macOS ARM64, and on Linux ARM64 and RV64GC under QEMU user mode.
Windows and macOS x86-64 have linked development evidence.
Official CI registration is pending.

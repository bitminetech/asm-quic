# `quic_stream_index` linked development proof

The [Lean reference](../../lean/Reference/QuicStreamIndex.lean) defines the
inverse of [stream-at](../../lean/Reference/QuicStreamAt.lean) on the
asm-quic stream table. The requirements and layout come from
`docs/reference/node.md`, `include/state.inc` and `quic_layout` at asm-quic
`813bbaa`. [ETHLIB at c8ebfeda](https://github.com/ethereum/EthLib/tree/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic)
covers QUIC wire, packet, key, protection and TLS operations. The stream
table is internal to asm-quic.

| ISA | Profiles | Expected | Proof |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicStreamIndexX86.lean) | [Proof](../../lean/Proofs/QuicStreamIndexX86.lean) |
| ARM64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicStreamIndexARM64.lean) | [Proof](../../lean/Proofs/QuicStreamIndexARM64.lean) |
| RV64GC | Linux | [Expected](../../lean/Expected/QuicStreamIndexRV.lean) | [Proof](../../lean/Proofs/QuicStreamIndexRV.lean) |

## Entry and execution

- State byte 928 holds the stream table offset of `1480 + 2520 * connectionCount`.
  The slot offset identifies the start of a 352-byte stream slot in a
  non-wrapping state extent. The configured stream count is at most 1,048,576.
- The caller lends two aligned u64 input words and an exclusive aligned
  u64 output word until return. The output is disjoint from state, both
  inputs, code and the x86-64 return word. The x86-64 entry has clear DF
  and an aligned, readable return word with a canonical continuation.
  ARM64 and RV64GC have 16-byte aligned stacks and return through LR or ra.
- ELF uses fixed coordinates. PE and Mach-O use a shared non-wrapping,
  page-aligned image slide. The loader and caller establish the code bytes,
  memory permissions and return address. RV64GC uses the pinned user-mode
  Sail configuration and stable ordinary RAM translation. Its output
  physical word is disjoint from code, mapped reads and their translation
  structures.
- The [arithmetic proof](../../lean/Proofs/QuicStreamIndexArithmetic.lean)
  bounds the product without overflow. For index `i`, the product is
  `i * (2^28 + 96)` and `96 * i < 2^28`. The shift therefore yields
  the exact inverse of the table offset calculation.
- Fetched execution retires seven x86-64, ten ARM64 and ten RV64GC
  instructions. RV64GC's terminal aligned fetch includes two padding
  bytes. Each call writes all eight output bytes, preserves the rest of
  memory and returns status zero with the required ABI frame preserved.

## Linked caller boundary

The three direct callers are `quic_stream_new`, `quic_stream_free` and
`quic_stream_out`. Their preparation computes the state-relative slot
offset and passes the stream table metadata pointer and two caller-frame
words. The [linked checker](../../tests/verification/check_stream_index_linked.py)
binds the preparation, call and result-consumer instructions in every
runner. The [integration proof](../../lean/Proofs/QuicStreamIndexCall.lean)
decodes those spans and proves the argument values, the direct target under
the image slide, and the identity of the value loaded from the output
cell. Creation stores it in the connection stream head, freeing loads it
into the unlink index register, and sending loads it into the stream slot
register or private stack word. The surrounding callers supply valid state,
stream pointers, frame storage and memory permissions.

The execution trace records retired PCs, fetch granules and the address
and width of each data access. The timing clause compares value-independent
costs assigned to those architectural events at equal public addresses.

## Linked development evidence

The seven runner artifacts use assembly revision
`caf7f4e62e58ca851deffff8fda996a018b743ec`. The manifest SHA-256 is
`ef8508f74a26153e4b688d7b5d333de217bcc99e09658ce1f5c8096c949f7d2a`.
The checker verifies each artifact digest, native format, ISA, execution
mapping, relocation and writable-page separation, leaf instruction
boundaries, and the three incoming edges. The binding report SHA-256 is
`b02d93a6875783531eb5a77c106a6d75be0ef6f6c8ca1dd7a0d860371e1a8563`.

The independently sealed statement sources come from
`eba931e94ed12d0efdc7322db6264787333c1dfb` and have
archive SHA-256 `82244a62983e49c4b916c2d1ea087336a1296bf248900d99a27858197ec0b79b`.
Lean 4.29.1 matched each profile against the sealed statements and reported
`propext`, `Quot.sound` and `Classical.choice`. The replay compiled the
candidate proofs with `-DElab.async=false -j1 -s 1048576` to accommodate
the kernel stack usage.

| Fresh kernel replay | Log SHA-256 |
|---|---|
| x86-64 | `213d2126127c82cbfbdaf65458ba86030eccd87c15d14d031db392aa0c3eb42a` |
| ARM64 | `1e048b137757c1ccb5a6c6224d0ae6582e69c3d7c1343f063725d11a489b6c81` |
| RV64GC | `eb315bab53b7cb23525b6ce0be7fef1aed2cc87454a652116da58013c84e597f` |

The three [reference vectors](../../tests/runner/lean/QuicStreamIndexVectors.lean)
cover the first two slots and the last slot of the largest table. The
integrated runner and loop suites passed on native Linux x86-64 and
macOS ARM64, and on Linux ARM64 and RV64GC under QEMU user mode.
Windows and macOS x86-64 have linked development evidence. Official CI
registration is pending.

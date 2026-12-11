# `quic_equal` linked development proof

The leaf compares both byte spans across the public count, writes the aligned
little-endian u64 equality result, and returns status zero. A zero count
writes 1 without reading either span. The reference forms bounded vectors
with `EthLib.Base.packBytes` and `EthLib.Base.readBytes` at ETHLIB
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The proof connects vector equality
to pointwise byte equality at every index below the count. [Function requirements](../reference/node.md#function-quic_equal) · [Reference](../../lean/Reference/QuicEqual.lean) · [Reference proof](../../lean/Proofs/QuicEqualReference.lean)

| ISA | Profiles | Expected | Proof |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicEqualX86_64Baseline.lean) | [Proof](../../lean/Proofs/QuicEqualX86_64Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicEqualARM64Baseline.lean) | [Proof](../../lean/Proofs/QuicEqualARM64Baseline.lean) |
| RV64GC | Linux | [Expected](../../lean/Expected/QuicEqualRISCV64Baseline.lean) | [Proof](../../lean/Proofs/QuicEqualRISCV64Baseline.lean) |

## Entry and execution

- The code, input and output addresses, count, stack and continuation
  are public. The byte contents are private and the result discloses
  their equality. The two read-only spans may overlap and need no alignment.
  The caller supplies the accessible extents, an eight-byte aligned count
  word and an exclusive eight-byte aligned output word. The output is
  separate from the inputs, leaf code and linked call and continuation.
- The ABI follows asm-standard Section 6 at
  `0db3e07f58a9ba89c5b6a46925b179de265ee7e8`. x86-64 enters with
  RSP equal to 8 modulo 16 and a canonical continuation in a readable,
  disjoint stack slot. ARM64 and RV64GC enter with a 16-byte aligned stack
  and return via LR or ra. The RV64GC proof uses pinned user-mode Sail
  configuration and ordinary RAM grants with stable translation. The
  physical output word is separate from protected storage, including
  translation structures, and the fetch proof requires exactly 44 code bytes.
- The native runs retire `10*n + 12` instructions on x86-64,
  `7*n + 11` on ARM64 and `9*n + 10` on RV64GC. The proofs cover the
  leased access footprint, return and ABI frame, memory outside the result,
  and comparison scratch cleanup. x86-64 clears the comparison-dependent
  flags and preserves DF. ARM64 clears NZCV. The RV64GC frame includes
  preserved registers, Sail choice state, tags, cycle counter and output.
- The linked proof checks all 29 direct calls and the first two instructions
  after each return. The continuation reads the result from the caller's
  stack and tests it. The modeled trace records retired PCs, fetch extents
  and each data access's address and width. Equal public inputs give
  identical traces. Timing equality uses fixed public history and
  value-independent costs for those events. [Linked sites](../../lean/Expected/QuicEqualImages.lean) · [Continuation proof](../../lean/Proofs/QuicEqualCall.lean)

## Linked development evidence

The seven runner artifacts use assembly revision
`9cbb4d5dc8be037edd467c6d1676f2b3247967cc`. The earlier ABI revision
`2ec30697547f0e6793ce0d4bb44fd3bdac24c605` exposed an ARM64
`quic_conn_find_odcid` caller-frame collision between connection lookup
locals and saved registers. The corrected revision reserves the equality
words after the existing lookup locals. All linked measurements and final
runtime evidence use the corrected revision.

| Leaf image | Bytes | SHA-256 |
|---|---:|---|
| x86-64 | 68 | `d8891bf6b1e6ea72a1fafca41c8cff700e43779b8707be5541efa61aef5e9857` |
| ARM64 | 68 | `b88f424681fe7f44b755f61dd3588f938df9bb5ac7e88ff8cf2d2c76d35ea19f` |
| RV64GC | 44 | `647a64c5e9bae005839b394ab23d59972c5e1f5d379777686bfa2be30523791b` |

The server replay in `quic_equal/final-replay.pygxkK/` uses proof revision
`4431f04cedb51e3af4b64cc95d767d1b4cb632aa`. Lean 4.29.1 matched all
seven theorem types against independently sealed Expected sources. The
axiom audit reported `propext`, `Quot.sound` and `Classical.choice`.
Fresh kernel replay passed on all three ISA modules. The cross-profile
binding compared the Lean image, entry, retired instruction sites and
call and continuation bytes against independent extraction from the
runners.

| Evidence | SHA-256 |
|---|---|
| Seven-runner manifest | `16b53491c0cc959588d8319573b15677b9e22abcf9f4dc9ae2df6908af8166b0` |
| Independent linked measurement | `84a6e7c25acc708ab84764d691df839dab17988430aebc5e1c7452ccb0aa2447` |
| Cross-profile binding log | `eab808ffd5f8c307d349d3ea2de90e680f38339fbba848532f3070cf78ba7973` |
| Evaluated model images and sites | `d5cb1c45f9d779c70d9ce900512a98e212c4346d97812bc958ad6b01edb5a387` |
| Candidate source archive | `5ca2bb7df22c0207a35c0e75e31303cbbe3687a24ddf7b575e62d95edf8a8426` |
| Exact-body shared Expected archive | `37ed8fff9329495bd52dc99472cbe7d5320170abe94db43e49be1417598dc5c1` |
| Final scoped and fresh-kernel replay | `7ef9975ee8c37cf6935d62f438db13d8c3603fce67f68f9fbfd996887acf1b9e` |

The replay log records the complete Expected archive digests and the
sealed ETHLIB compatibility patch, SHA-256
`86b7a222cee197e20e60e6127ef5d40fb189c490b34d443d8112242ef1fc306a`.
The patch updates two theorem names used by an unrelated xor proof for
Lean 4.29.1. The reference uses the pinned byte helper definitions.
The ISA sources are x86lean `2a32a6ec0b5ddfe625f3720ac647082830390917`,
ARM64 `b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`, and
sail-riscv-lean `51c635c460125ac87955d061fcd902ce03b8011f` with
lean-sail `079463134b9c50450b8393e1566a09fc492a34d9`.

Integrated vector and loop checks passed on native Linux x86-64, Linux
ARM64 and RV64GC under QEMU user mode, and native macOS ARM64.
Windows ARM64, Windows x86-64 and macOS x86-64 have linked artifact and
kernel evidence. Official CI registration and matrix ticks are pending.

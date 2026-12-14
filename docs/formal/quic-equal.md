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
  their equality. The two read-only spans may overlap. Both bases must
  be eight-byte aligned. The three direct callers stage arbitrary wire
  cursors in aligned stack slots and clear the copies after use.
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
- The linked proof checks all 21 direct calls and the first two instructions
  after each return. The continuation reads the result from the caller's
  stack and tests it. A separate theorem checks the displacements of the
  14 tail jumps from `quic_cid_is` and `quic_bytes_is` under any common slide.
  Those jumps inherit the wrapper return address. Their argument staging
  and return paths are obligations of each wrapper's proof. The modeled trace records retired PCs, fetch extents
  and each data access's address and width. Equal public inputs give
  identical traces. Timing equality uses fixed public history and
  value-independent costs for those events. [Linked sites](../../lean/Expected/QuicEqualImages.lean) · [Continuation proof](../../lean/Proofs/QuicEqualCall.lean)

## Current registration

The [CI verifier](ci-verification.md) checks the same model bytes for every OS on an ISA. It compares each runner's decoded instruction boundaries, incoming calls, continuations and tail jumps with the Lean declarations relative to the checked symbol. Both displacement theorems quantify over the linked base and the loader's common slide.

## Linked development evidence

The seven runner artifacts use assembly revision
`a9e70b6d91d8ad93ff56689f778dd22e27629100`. The earlier ABI revision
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

The server replay in `quic-equal-aligned-agent/solo/replay.uHpAhkJd/` uses proof revision
`5b0886301237968b0ae11f1d354d9126dfd55b63`. Lean 4.29.1 matched all
seven theorem types against independently sealed Expected sources. The
axiom audit reported `propext`, `Quot.sound` and `Classical.choice`.
Fresh kernel replay passed on all three ISA modules. The cross-profile
binding compared the Lean image, entry, retired instruction sites and
direct call, continuation and tail jump bytes against independent extraction from the
runners.

| Evidence | SHA-256 |
|---|---|
| Seven-runner manifest | `c18a7cd9f94064bf7e9d3feacec693bde0794b4aecbba99a8ac699b8f3210de9` |
| Independent linked measurement | `a51891376dd7633c2a9164f320dc680c4f38cbfb1b57eb2f6157d22d95167c76` |
| Evaluated model images and sites | `dccc2d7f7bf4186908ab364d38dbd5141d22eece4798313405523e4291f93fa1` |
| Candidate source archive | `8ecad8eeee417ae65043e6b08a14493568030cc21190258e251297b7f086d097` |
| Expected source archive | `f0c1d207e47d423cef66c81cfce634f88185450dcc9c49246285bbb203df4b1f` |
| Scoped and fresh-kernel replay | `23e3109d5b5f96e5556e6e068b7b7760c802f2102abf8cbced9721bc526b3fc9` |
| Seven isolated body runs | `ae1da04597132ff5c477099827510232c99f10b832dcd672773bbb99d7fa7114` |

The [link checker](../../tests/verification/check_equal_linked.py) compares
[Lean's image export](../../tests/runner/lean/QuicEqualImages.lean) against
all seven runners. The [Lean vectors](../../tests/runner/lean/QuicEqualVectors.lean)
and [C fixture](../../tests/runner/equal_image_vectors.c) cover 2,407 cases,
including empty and overlapping inputs and a difference at each index.
Each linked body passed in an isolated Linux harness for its ISA. The
macOS ARM64 body also passed natively.

The replay checked the ETHLIB compatibility copy of `Base/Bytes.lean`,
SHA-256 `56f4cb6b2cd7f5901af393bc15ea7ac13bb59a668ca7802beb9307522174a5ef`.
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

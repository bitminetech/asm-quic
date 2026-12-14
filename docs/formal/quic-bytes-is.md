# `quic_bytes_is` linked development proof

The [function contract](../reference/certificates.md#function-quic_bytes_is)
takes two spans with separate public lengths. It returns status zero and
writes one little-endian u64. The result is 1 exactly when the lengths and
all paired bytes agree. When the lengths differ, the core writes 0 without
reading either span. The [Lean reference](../../lean/Reference/QuicBytesIs.lean)
uses the fixed-count equality reference with ETHLIB `Base.Bytes` from
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
The [reference proof](../../lean/Proofs/QuicBytesIsReference.lean) expresses
the result as length equality and pointwise equality of the bounded spans.

| ISA | Profiles | Expected | Proof |
|---|---|---|---|
| ARM64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicBytesIsARM64Baseline.lean) | [Proof](../../lean/Proofs/QuicBytesIsARM64Baseline.lean) |
| x86-64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicBytesIsX86_64Baseline.lean) | [Proof](../../lean/Proofs/QuicBytesIsX86_64Baseline.lean) |
| RV64GC | Linux | [Expected](../../lean/Expected/QuicBytesIsRISCV64Baseline.lean) | [Proof](../../lean/Proofs/QuicBytesIsRISCV64Baseline.lean) |

The shared [baseline instantiation](../../lean/Expected/QuicBytesIsBaseline.lean)
uses asm-standard revision `0db3e07f58a9ba89c5b6a46925b179de265ee7e8`.
The proofs establish status, reference result, output write and memory frame, bounded
execution, ABI return, leased access bounds and the callee's entry
requirements in the matching-length branch. That branch transfers directly
to the [checked `quic_equal` image](quic-equal.md). The pair of lengths,
addresses, code placement, stack and continuation are public. Fixed public
inputs determine the retired instruction and access trace, including the
callee suffix. The timing statement uses value-independent costs under fixed
public machine history. The RV64GC proof assumes ordinary user-mode RAM under
stable translation and the platform's physical non-aliasing guarantees.

## Current CI binding

The [wrapper checker](../../tests/verification/check_comparison_wrappers.py)
extracts both entry addresses and the wrapper image from the reviewed Lean
definitions. It compares six calls across the certificate and handshake paths,
their inherited return addresses and the next two instructions. It also
checks the wrapper instruction boundaries, the tail transfer and the file
mappings and fixups under the common slide. Replay requires the matching
`quic_equal` proof on the same executable and target. CI rejects a missing
callee or disagreement about the tail site, encoding or destination.

## Earlier linked development evidence

All seven runners were linked from assembly and caller revision
`54ea25a5a300683b6a8ec244e2d3f28cd96f1eb4`. The artifact inspection
covers all ten incoming call sites in each runner, their argument setup and
result loads, the direct tail transfer, and the actual callee image.
The Lean proofs start at the callable entry and finish at the continuation.

| ISA | Leaf bytes | SHA-256 |
|---|---:|---|
| ARM64 | 48 | `eea39fe5f77a1d24c54b5074cd4464d734a5e91bb2f92f90362a5d1d3fe95ae0` |
| x86-64 | 33 | `470e3e3ff2f0021a1eba36ce3ca529e57b108c149abbc734b947654e29fbc4e7` |
| RV64GC | 44 | `75e67f3b71b127265171d060471638e9eaff09a7db025adc116ef4894c173385` |

| Evidence | SHA-256 |
|---|---|
| Seven-runner manifest | `fd7189863d1ae64977a1befa02a6c7f66a16c4131288180ed62f718c45af7188` |
| Independent linked images and sites | `62decfd0782007fd2b52c3e440020daa5716741c2f4f97b01af20655e279db10` |
| ARM64 sealed expected source | `42573fde03f5c2c4e8e10686577d2bfdb579b54287aff18ad8d693f9d6b81f95` |
| x86-64 sealed expected source | `6658d098b1da0a8c6aced21d12a81afa9e73e8c4661cafa19afb761a0c87544a` |
| RV64GC sealed expected source | `14834d06847e2ecc8115f336690335d7ca107487d18286895551fbfcdaf3af27` |
| ARM64 independent statement and kernel replay | `d77ae9b41046e42ec012f9e6dcc6a19f3e4dbd068b5bc06317d56a8d7756086a` |
| x86-64 independent statement and kernel replay | `e21679c4838026dff296fe18196b3e3bf75ae935de7022a78b30fe4e00ebe31e` |
| RV64GC independent statement and kernel replay | `c7078fbb9edae7149decc90b6b489634cd8c571613851aa7418f26a59dd9ae53` |
| Lean comparison of all seven registered images against linked bytes | `67d13a831a598cc076d8e6e1102fc56f996ee5c121600d3f70401b8579f3fc12` |

Lean 4.29.1 rebuilt the candidate proofs against the independently sealed
statements. All seven theorem type checks and fresh kernel replays passed.
The transitive axiom audit reported only `propext`, `Classical.choice` and
`Quot.sound`. The ISA sources are x86lean
`2a32a6ec0b5ddfe625f3720ac647082830390917`, ARM64
`b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`, and sail-riscv-lean
`51c635c460125ac87955d061fcd902ce03b8011f` with lean-sail
`079463134b9c50450b8393e1566a09fc492a34d9`.

The linked runners and focused 13-vector checks passed on Linux x86-64,
Linux ARM64, Linux RV64GC and native macOS ARM64. The focused vectors include
matching and mismatched lengths, empty spans, unaligned spans, byte
differences at several offsets, and surrounding sentinels. Windows ARM64,
Windows x86-64 and macOS x86-64 have linked image and kernel evidence.

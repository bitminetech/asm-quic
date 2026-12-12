# DER header verification

`quic_der_next` reads a raw DER byte span and an aligned little-endian u64
extent. It returns status zero and writes an aligned 24-byte record with
the tag, content start offset and content stop offset. Both offsets are
relative to the input pointer. Status two leaves the output unchanged.
The caller supplies independent borrowed input and output spans and keeps
the writable record disjoint from the leaf code and caller frame.
[Function contract](../reference/certificates.md#function-quic_der_next)

The independent reference adapts `EthLib.Serialization.Der.headerAt`
from ETHLIB `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The extraction
preserves zero-tag and high-tag rejection, definite shortest-form lengths
and truncation checks. The adapter caps content at 65,535 bytes and
collapses the error variants to status two. The independent theorem
`Quic.DerNext.reference_correct` proves that this adapter satisfies the
requirements for every byte array.
[Reference](../../lean/Reference/QuicDerNext.lean)
[ETHLIB lock](../../lean/Imports/ethlib.lock.json)
[Reference theorem](../../lean/Proofs/QuicDerNextReference.lean)

| ISA | Profiles | Expected type | Proof status |
| --- | --- | --- | --- |
| ARM64 | Linux, Windows, macOS | [ARM64 baseline](../../lean/Expected/QuicDerNextARM64Baseline.lean) | [Fetched equality](../../lean/Proofs/QuicDerNextARM64.lean) |
| x86-64 | Linux, Windows, macOS | [x86-64 baseline](../../lean/Expected/QuicDerNextX86_64Baseline.lean) | [Fetched equality](../../lean/Proofs/QuicDerNextX86_64.lean) |
| RV64GC | Linux | [RV64GC baseline](../../lean/Expected/QuicDerNextRISCV64Baseline.lean) | [Fetched equality](../../lean/Proofs/QuicDerNextRISCV64.lean) |

The seven run proofs follow fetched instructions through return and bound
each run by 42 retired instructions. They account for reads from the length
and DER spans and confine stores to the output record. ARM64 and RV64GC
preserve permissions and return through the link register. The x86-64
proof uses the pinned flat-memory model and accounts for the return word
and stack advance. The comparison treats certificate bytes, length,
addresses and the continuation as public.

## Linked executable evidence

The exact assembly revision is `8ed16542c32ab98db847cb4ff118ac2851830bbd`.
Paths are relative to the verification server's evidence root.

| Artifact | SHA-256 |
| --- | --- |
| `trusted/artifacts-8ed1654/runners.json` | `52a1915d7e52da795a065923ecc74d782915d75f4743bb899a335fd31de042f5` |
| `integration/quic-der-next-linked-8ed1654.json` | `ebcdccd4882538906161335877e08c2258a97e688ab6b50f9f93c498eaf6acd1` |
| `quic-der-next-agent/quic-der-next-linked-check-v3.log` | `afa3f7ad0d6a54b2bb07c322a47d9cae2a9aaff644d42466aab7175265210755` |
| `quic-der-next-agent/quic-der-next-arm-replay-v2.log` | `ef8a5742bc52263b3f6cb4ae6683d589b50c5db37be22ef7435f9c62a662b1dc` |
| `quic-der-next-agent/quic-der-next-x86-replay-final.log` | `5656993e8548de57437f2379373ec1efdf249935a584d2c5d3cb719d5e9bc564` |
| `quic-der-next-agent/quic-der-next-rv-replay.log` | `7ac337a3b58ef8d3f4374f4cb7e3fad4e50ca2bff0f472ff1a5829e78ad38e16` |
| `trusted/der-next-reference-bbc4ced/source.tar` | `225a9adb91cf5c6fb46b8f7ee94bbfa9bef96548741105ddf289967aff7a2a57` |
| `trusted/der-next-arm64-07324d9/source.tar` | `00080eb048f7a6e5ff071ca331405b75f2501357aa458db6fa40e30d4ab7c1c2` |
| `trusted/der-next-x86_64-4ad150f/source.tar` | `f07266f1e36d186254b1c2116a3adbb210b306f33e2ed06f78fa68de6c901486` |
| `trusted/der-next-riscv64-4ad150f/source.tar` | `172f4a271ebc56dba03031268754e1676cb1f7417ada1e59017e14b1c0b00ca0` |

| Runner | Linked entry | Leaf bytes |
| --- | --- | ---: |
| linux-arm64 | `0x24a5d0` | 160 |
| linux-riscv64 | `0x50490` | 160 |
| linux-x86_64 | `0x23a190` | 165 |
| macos-arm64 | `0x10000afc0` | 160 |
| macos-x86_64 | `0x10000b550` | 165 |
| windows-arm64 | `0x140014270` | 160 |
| windows-x86_64 | `0x140015a20` | 165 |

Each runner has one direct call from `quic_der_take`, two from
`quic_cert_exts` and four from `quic_cert_check`. The leaf has no
callees. The linked check verifies the argument setup, direct targets,
continuation bytes, branch sites, image, and executable mapping. The
x86-64 inline label strings following `quic_retry_tag` contain three
byte sequences that linear disassembly renders as incoming branches.
The receipt identifies those exact bytes.
[Linked executable checker](../../tests/verification/check_der_next_linked.py)

## Replay and vectors

The scoped replay rebuilds each expected closure from its sealed archive,
checks its hashes after the candidate build, compares the exact expected
theorem statements and axiom closures, rechecks the proof with a fresh
kernel, and compares the seven proof images to the linked bytes. The seven
statements and the reference have only `propext`, `Quot.sound` and
`Classical.choice` in their axiom closures.
[Scoped replay](../../tests/verification/replay_der_next_scoped.sh)

The C fixture passed 65,696 calls per profile on Linux ARM64, Linux
x86-64, Linux RV64GC and macOS ARM64. It covers all 65,536 initial byte
pairs and 20 boundary inputs at eight alignments. The matching Lean
fixture checks the same inputs against the reference. The SHA-256 of the
C fixture is `10c0de6f5703a1a4b4ab8ad2b2f54567d0eae9659e393b6362d8dbe09f2a2842`.
[C fixture](../../tests/runner/der-next/vectors.c)
[Lean fixture](../../tests/runner/lean/QuicDerNextVectors.lean)

Runtime logs are under `quic-der-next-agent/focused-counted-8ed1654/`.

| Log | SHA-256 |
| --- | --- |
| `linux-arm64.log` | `ef5173da8157972ac131b8445cc9cee046c10df842b146f1f42089b3c1822066` |
| `linux-x86_64.log` | `de0994410fca29b1f0bc3c3fc52bb7a067f476cb3e7d1041161a03e2db3899a5` |
| `linux-riscv64.log` | `54be0841d4818dfa131b1d60cdc80f50e6ea53f3c4be03f5cd5a16caaa145946` |
| `macos-arm64.log` | `1eb7c70386047e882a3cd14e41d9cdfb1627520ba215b0acc8c0ac74d4d58e58` |

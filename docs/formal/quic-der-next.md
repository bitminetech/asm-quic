# DER header verification

`quic_der_next` reads a DER span backed by an eight-byte-aligned buffer.
A separate descriptor supplies the readable byte count and the DER cursor
offset. The caller establishes that the complete backing span is readable,
the cursor calculation cannot wrap, and the output is disjoint from the
input buffers and execution regions. The function writes a tag, content
start and content stop to an eight-byte-aligned 24-byte output on success. Both output
offsets are relative to the DER cursor. Status two leaves the output
unchanged. [Function contract](../reference/certificates.md#function-quic_der_next)

The reference adapts `EthLib.Serialization.Der.headerAt` from ETHLIB
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. It preserves zero-tag and
high-tag rejection, definite shortest-form lengths and truncation checks.
The adapter caps content at 65,535 bytes and maps rejection to status two.
`Quic.DerNext.reference_correct` proves agreement with the requirements
for every byte array.
[Reference](../../lean/Reference/QuicDerNext.lean) ·
[ETHLIB lock](../../lean/Imports/ethlib.lock.json) ·
[Bridge proof](../../lean/Proofs/QuicDerNextReference.lean)

## Equal

| ISA | Profiles | Expected statement | Fetched proof |
| --- | --- | --- | --- |
| ARM64 | Linux, Windows, macOS | [ARM64](../../lean/Expected/QuicDerNextARM64Aligned.lean) | [ARM64](../../lean/Proofs/QuicDerNextARM64Aligned.lean) |
| x86-64 | Linux, Windows, macOS | [x86-64](../../lean/Expected/QuicDerNextX86_64Aligned.lean) | [x86-64](../../lean/Proofs/QuicDerNextX86_64Aligned.lean) |
| RV64GC | Linux | [RV64GC](../../lean/Expected/QuicDerNextRISCV64Aligned.lean) | [RV64GC](../../lean/Proofs/QuicDerNextRISCV64Aligned.lean) |

On RV64 each of the three aligned stores uses the physical translation of
its own virtual word. The proof requires a linear mapping within each
word and excludes aliases of the written bytes. It covers outputs that
straddle two pages with nonconsecutive physical frames. Byte preservation
outside the output follows from virtual address separation and the
no-alias condition.

The fetched cursor setup composes with the fetched header parser. The
x86-64 bound is 43 retired instructions and the ARM64 and RV64GC bound is
44. The x86-64 flat-memory model accounts for the return word and stack
advance. ARM64 and RV64GC use link-register returns and preserve memory
permissions and translation controls under their target models. RV64GC
uses guest-anchored ordinary RAM grants for the descriptor and each mapped
fetch. The public key contains the peer-certificate bytes in the DER span,
its bounds, the access addresses and the continuation. The backing prefix
and previous output bytes are outside the reference and public observation.

## Linked executable evidence

The assembly revision is `df7a7b74faaa1f8ed13a65cab1d87f1ce8f7e8d7`.
Paths below are relative to the verification server's evidence root.

| Artifact | SHA-256 |
| --- | --- |
| `trusted/artifacts-df7a7b7/runners.json` | `bd4f9bab0c3d1805bf5fc3f3f12a0c62e9435274dac8f184c4cff90d5bf206fb` |
| `integration/quic-der-next-linked-df7a7b7.json` | `0054fe32bd3c5d7f13530954a4355519b52b6b955aad9d0aeede7f01e7f0e9d6` |
| `integration/quic-der-next-staging-linked-df7a7b7.json` | `77e291efe99a2b2d35658faff68f084b46bf2486c20c24229aefdbb64488fd9e` |
| `trusted/der-next-reference-bbc4ced/source.tar` | `225a9adb91cf5c6fb46b8f7ee94bbfa9bef96548741105ddf289967aff7a2a57` |
| `trusted/der-next-aligned-arm64-ba53bbb/source.tar` | `1fc4f80e15875554f1e733728c195f9ff532475f79ca96f56c49cce39ef8d84f` |
| `trusted/der-next-aligned-x86_64-ba53bbb/source.tar` | `d88945beb65c683b7b935f3b7f4b40c214078bbad2936f3a476506a92361fb97` |
| `trusted/der-next-aligned-riscv64-987e2a8/source.tar` | `6af35c0c3a841228962b554f651d98fb7e7498bbac6d6c715c1594646614e754` |
| `quic-der-next-aligned-agent/linked-audit.log` | `868375440e6b1d5e86c4b0a94c80941b59c2e40a9905b6bdf80046849d118188` |
| `quic-der-next-aligned-agent/arm64-replay.log` | `73b4e09e1d9764f0b8a3baed46cff6aa89ead4f4620e5ab3bfebe809666d2929` |
| `quic-der-next-aligned-agent/x86_64-replay.log` | `6d0668fb248c5ff08fe710636e24857ff275493b93a37b66ddeec71ce76b7f79` |
| `quic-der-next-aligned-agent/riscv64-replay.log` | `ecc53d121a4d0eba787d38d8b4aab282c704ffe9933e915e7891de779a89515b` |
| `integration/focused-images-df7a7b7/quic_der_next.log` | `d91249adfc15771ff56cc52456c0fc707633b5cf53de445974cf9c6b9d85a4de` |

| Runner | Linked entry | Leaf bytes |
| --- | --- | ---: |
| linux-arm64 | `0x24a0e0` | 168 |
| linux-riscv64 | `0x4fdb0` | 168 |
| linux-x86_64 | `0x239bd0` | 169 |
| macos-arm64 | `0x10000af90` | 168 |
| macos-x86_64 | `0x10000b550` | 169 |
| windows-arm64 | `0x140014240` | 168 |
| windows-x86_64 | `0x140015a20` | 169 |

The current runner contains five direct calls from `quic_cert_exts` and four
from `quic_cert_check`. The certificate verifier supplies an aligned
byte-list part. The TLS Certificate parser supplies seven preceding bytes
inside the message extent. Each legacy caller forms an aligned window
through its checked end and stores the cursor's byte displacement in the
descriptor. Nested DER end positions remain within that window. The leaf
reads only the descriptor and the guarded DER header bytes, with the
platform return word read on x86-64.

The leaf has no callees. The linked check verifies the call argument
setup, direct targets, continuation bytes, branches and executable image
mapping. It identifies the inline QUIC label bytes that x86-64 linear
disassembly interprets as three incoming branches. The last RV64GC fetch
is the four-byte return and fits entirely inside the leaf image. The
pinned manifest identifies the LLVM disassembler used by the check. The
execution contracts assume the loader maps that image and its caller
continuations at the registered slide.
[Linked executable checker](../../tests/verification/check_der_next_linked.py)

## Replay and vectors

The scoped replay rebuilds the sealed candidate-free source closures
using Lean 4.29.1 and the pinned ISA models. It compares the exact
statement and axioms, runs a fresh kernel replay, and compares the proof
image to the linked bytes for each profile. It also compares the ETHLIB
`headerAt` extraction to the read-only snapshot and checks the reference
vectors. The statement audit permits `propext`, `Quot.sound` and
`Classical.choice`. [Scoped replay](../../tests/verification/replay_der_next_scoped.sh)

The C fixture checks 65,536 initial byte pairs and 20 boundary inputs at
24 cursor offsets. All seven isolated linked bodies passed 66,016 calls.
The matching Lean fixture checks the DER span against the frozen reference. The C fixture
SHA-256 is
`b9f93ac94629021929757bb1398062f232546fd76da6d18fbe76bf5c574f2844`.
[C fixture](../../tests/runner/der-next/vectors.c) ·
[Lean fixture](../../tests/runner/lean/QuicDerNextVectors.lean)

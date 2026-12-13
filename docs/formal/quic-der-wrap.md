# DER wrapper verification

`quic_der_wrap` writes a low-tag-number DER element to a caller-provided
destination buffer. The aligned argument record carries the tag, the content
length and two byte offsets. The caller establishes the source and destination
extents independently. The return value is status zero and the aligned length
output holds the number of bytes appended. The implementation preserves every
byte outside the appended span and the length output.
[Function contract](../reference/certificates.md#function-quic_der_wrap)

The independent reference encodes the minimum-width definite length specified in
X.690. `Quic.DerWrap.headerAgrees` proves that the resulting element decodes with
`EthLib.Serialization.Der.headerAt` for every permitted tag and content length
through 65,535. The proof checks the tag and the exact start and end of the
content. The scoped replay compiles `Der` and `ByteOrder` from ETHLIB revision
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
[Reference](../../lean/Reference/QuicDerWrap.lean)
[ETHLIB agreement theorem](../../lean/Requirements/QuicDerWrap.lean)

| ISA | Profiles | Sealed expected type | Candidate |
| --- | --- | --- | --- |
| ARM64 | Linux, macOS, Windows | [Expected](../../lean/Expected/QuicDerWrapARM64.lean) | [Fetched equality](../../lean/Proofs/QuicDerWrapARM64.lean) |
| x86-64 | Linux, macOS, Windows | [Expected](../../lean/Expected/QuicDerWrapX86_64.lean) | [Fetched equality](../../lean/Proofs/QuicDerWrapX86_64.lean) |
| RV64GC | Linux | [Expected](../../lean/Expected/QuicDerWrapRISCV64.lean) | [Fetched equality](../../lean/Proofs/QuicDerWrapRISCV64.lean) |

The fetched execution proofs cover the ABI, output, memory frame, concurrent
borrow conditions, safety and control-flow and address observations. The public
observations depend on the argument pointers, independent extents, offsets,
count and return context. Tag and payload values are private. The ABI follows
section 6 of the architecture standard at revision
`0db3e07f58a9ba89c5b6a46925b179de265ee7e8`. The bounds are
40 plus four instructions per content byte on ARM64 and 40 plus six per
content byte on x86-64 and RV64GC. The x86-64 model tracks the caller's return
slot and stack advance. The RV64GC Sail model uses live mapped RAM reads and
guest-bound grants for the particular fetch, load and store.

## Linked executable evidence

All profiles link the leaf from assembly revision
`36c6742be47cb66c7d4a8d10d11d2b3183851433`. Each linked runner has eleven
direct call sites in `quic_cert_build`. The caller rounds each byte cursor
back to an aligned base, passes the two offsets in its local argument record and
advances the original destination cursor by the written count. The leaf has
zero outgoing calls.

| Profile | Entry address | Leaf bytes |
| --- | --- | ---: |
| Linux ARM64 | `0x24c2c0` | 120 |
| macOS ARM64 | `0x10000cfb0` | 120 |
| Windows ARM64 | `0x140016260` | 120 |
| Linux x86-64 | `0x23c030` | 111 |
| macOS x86-64 | `0x10000d7b0` | 111 |
| Windows x86-64 | `0x140017c80` | 111 |
| Linux RV64GC | `0x51ab0` | 106 |

The RV64GC comparison also checks the two linked padding bytes read by the
final aligned fetch. Paths below are relative to the verification server's
evidence root.

| Evidence | SHA-256 |
| --- | --- |
| `trusted/der-wrap-reference-36c6742/source.tar` | `cbd7c2bfff7898bc009eba1b50f18b1d4790d60ed7d2b9be2f67f20250161629` |
| `trusted/der-wrap-expected-148e481/source.tar` | `7c70da0b2b99fb82c0af0f7eeaec0723ed83da01446fc614e176add34bf4c39f` |
| `trusted/der-int-put-ethlib-c8ebfed/source.tar` | `9025e628ee8728bcf727db3d8c57ac66249efbaa133107c7666196f3987cfbbe` |
| `trusted/artifacts-36c6742/runners.json` | `5f570ff4d1056441a3c5b59ebeb38098f0d5e27089e31618e3ed14843b743526` |
| `integration/quic-der-wrap-linked-36c6742.json` | `fe9fd8a6ce304b338ec567d166d5a547d54f4e8c7f4b1a6bce0c0d24591d20e6` |
| `integration/focused-images-36c6742/quic_der_wrap.log` | `ec0ddf8127f2186a0a50437b1654338a2b3106d95323523d448210f960a48e29` |
| `quic-der-wrap-agent/final-replay-arm64.log` | `3d5fd99c8f0ed3f528d90f0245425af3ce043720ac3ac0ed3cbbd1afacd96e74` |
| `quic-der-wrap-agent/final-replay-x86_64.log` | `8332027460b366afcf37ba1de57dcced2397948cf2b9f0e27f68158a8280d4d9` |
| `quic-der-wrap-agent/replay-riscv64.log` | `de3213e20c73b2270567ad3993dc2dae294c61f808722aee9012564d0cab9675` |

## Replay and vectors

Run the scoped replay with an ISA argument of `arm64`, `x86_64` or `riscv64`,
followed by the evidence root and the Lean 4.29.1 bin directory. Each run
rebuilds the sealed expected closure before the candidate proofs, checks the
expected statements and axiom closures against the Lean allowlist, runs
`leanchecker --fresh`, compares linked code bytes and verifies the registered
calls. It uses the ISA model roots pinned at `f237434` for ARM64, `3a1ce9d` for
x86-64 and `4d891dd` for RV64GC. The checked proofs and the ETHLIB agreement
theorem use `propext`, `Quot.sound` and `Classical.choice`.
[Scoped replay](../../tests/verification/replay_der_wrap_scoped.sh)
[Linked artifact checker](../../tests/verification/check_der_wrap_linked.py)

The focused C fixture passed 15,416 cases per profile using the exact isolated
function bytes in Linux ELF. It exercises tag and length boundaries, all low
three-bit source and destination offsets, and preservation of adjacent bytes.
Its SHA-256 is
`9da1fa6a8616e2ea5dadeb736c970c4b4b6fce987154405e2f8dec62cc84f6f0`.
The Lean fixture checks 45 canonical elements against the independent
reference and the full ETHLIB reader.
[C fixture](../../tests/runner/der_wrap_image_vectors.c)
[Lean fixture](../../tests/runner/lean/QuicDerWrapVectors.lean)

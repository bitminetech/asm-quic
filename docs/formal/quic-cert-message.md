# TLS Certificate message verification

`quic_cert_message` writes the TLS 1.3 Certificate handshake message with one
opaque certificate, an empty request context and an empty extension vector.
The caller supplies independent accessible extents in the aligned request.
A destination byte offset permits unaligned packet cursors. Status zero
publishes the byte count and changes only the message span and count output.
The two failure statuses preserve both output buffers.
[Function contract](../reference/tls.md#function-quic_cert_message)

`Quic.CertMessage.wireAgrees` establishes agreement between the specification and
`EthLib.Networking.Quic.Tls.Messages.encodeList` for certificates of 1 to
512 bytes. The replay rebuilds the ETHLIB source closure pinned at
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
[Reference](../../lean/Reference/QuicCertMessage.lean) ·
[Wire theorem](../../lean/Proofs/QuicCertMessageReference.lean)

| ISA | Profiles | Frozen statement | Candidate evidence |
| --- | --- | --- | --- |
| ARM64 | Linux, macOS, Windows | [Expected](../../lean/Expected/QuicCertMessageARM64.lean) | [Fetched equality](../../lean/Proofs/QuicCertMessageARM64.lean) |
| x86-64 | Linux, macOS, Windows | [Expected](../../lean/Expected/QuicCertMessageX86_64.lean) | [Fetched equality](../../lean/Proofs/QuicCertMessageX86_64.lean) |
| RV64GC | Linux | [Expected](../../lean/Expected/QuicCertMessageRISCV64.lean) | [Fetched equality](../../lean/Proofs/QuicCertMessageRISCV64.lean) |

The proofs check the leaf ABI, memory frame, rollback, safety, instruction
bound, independent prior output and paired public observations. Certificate
bytes may differ between paired input states. The RV64GC proof uses Sail
instruction fetch and retirement, with guest-anchored mapped RAM grants for
request, certificate, destination and count accesses.

## Linked executable evidence

The seven runners link revision `f855a0d8fecb61f12df96dab9695ad3050dcacc8`.
Each linked leaf has two incoming calls in `quic_client_finish` and
`quic_server_flight` and zero outgoing calls. ARM64, x86-64 and RV64GC images
occupy 188, 173 and 184 bytes respectively. The x86-64 leaf consumes the
caller-provided return slot. ARM64 and RV64GC use no stack. The ABI follows
section 6 of the architecture standard at
`0db3e07f58a9ba89c5b6a46925b179de265ee7e8`.

| Evidence path relative to the verification root | SHA-256 |
| --- | --- |
| `trusted/cert-message-reference-9d40e85/source.tar` | `55c82a9a25fdb3c27ad5b5d04319bf35e712bfe872c13427c6292aa90dd7caef` |
| `trusted/cert-message-expected-6a7e9f2/source.tar` | `86018b59d8781592ab2e231b16cab249f1c86c0222623666605b141bc18e60a7` |
| `trusted/tls-append-ethlib-c8ebfed/source.tar` | `14c8a5523ebaff0dbb5701c357611ede83e1b2ce20cfc119075d35c2664c4aff` |
| `trusted/artifacts-f855a0d/runners.json` | `75ed37e9cbac82d4a984db7ecd3682e5079dad409760df9f9ba82b14f003b5ee` |
| `integration/quic-cert-message-linked-f855a0d.json` | `dd84cdd966afe863c01f7aa2304e6c24941449c9aa2ede31e048db23fa64209e` |
| `integration/focused-images-f855a0d/quic_cert_message.log` | `75f379a9a4f002dc5a7f9840a5261745475bd31684110a9d487b4c293f5f5c4e` |
| `quic-cert-message-agent/replay-arm64.log` | `c685d433616d30be29dbb0ca473f2913e3d79616dae3e4847c7e670f44f83d22` |
| `quic-cert-message-agent/replay-x86.log` | `3fbc48d08704ffba6807fca6af32c9db77ab0f1378a09007636d98ad9b887999` |
| `quic-cert-message-agent/replay-rv.log` | `e27b059c87a36b7024ada1b93c7afac7b4863b8d9bedcb8461c5207a8ea8ec65` |

The focused fixture exercised 16,392 cases per linked image, covering capacity,
source extent, invalid count and offset, unaligned packet cursors, and
preservation of the pre-call output and adjacent bytes. The Lean fixture
exercises all supported lengths against the wire encoder and checks the same
status matrix.
[C fixture](../../tests/runner/cert_message_image_vectors.c) ·
[Lean fixture](../../tests/verification/QuicCertMessageReferenceVectors.lean)

Run the scoped replay with the evidence root, the Lean 4.29.1 bin directory
and a new output directory. It builds the candidate-free source closure
first, checks each selected profile theorem against the sealed statement and
axiom allowlist, replays with `leanchecker --fresh`, and compares the exact
linked bytes and call sites for all seven images. All checked theorems use
`propext`, `Quot.sound` and `Classical.choice`. The optional fourth argument
selects `arm64`, `x86_64`, `riscv64` or `all`. The default is `all`.
[Scoped replay](../../tests/verification/replay_cert_message_reference.sh) ·
[Artifact checker](../../tests/verification/check_cert_message_linked.py)

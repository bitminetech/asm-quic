# quic_frame_ack development evidence

The parser accepts separate state, request, packet, scratch, and result
buffers. The receive caller lends the authenticated packet and initializes
the disjoint workspace size header after packet opening has finished.
Validated ranges are inclusive and ordered from highest packet number to
lowest. All ranges reach recovery, including ranges acknowledging packets
that have already left the sent-packet ring.
[Function contract](../reference/packets.md#function-quic_frame_ack)

## Reference and portable proofs

The reference implements [RFC 9000 §19.3](https://www.rfc-editor.org/rfc/rfc9000.html#section-19.3)
using the [ETHLIB varint decoder at c8ebfeda](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Varint.lean).
The validated list is the ACK range input of
[RFC 9002 Appendix A.7](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.7).
The agreement of the local reference with the prose requirements is subject
to review. The checked vectors include the 65- and 750-range ACKs,
exponent-20 scaling at the 64-bit boundary, illegal packet numbers, range
underflow and every truncated prefix of an ACK_ECN vector.
[Reference](../../lean/Reference/QuicFrameAck.lean)
[Reference vectors](../../tests/verification/QuicFrameAckVectors.lean)

The separate scratch begins 2,000 bytes into the receive workspace.
Its 12,336 bytes include the size header, 48 bytes of field temporaries
starting at relative offset 64 and 763 range pairs starting at offset 128.
The checked arithmetic bounds show that the caller's packet input ends
before the workspace starts, every successful additional pair consumes at
least two bytes under the decoder-width premise, and every guarded store
is aligned and fits. The range inequalities establish the two guarded
subtractions and the gap between successive ranges. Delay saturation
preserves both the confirmed cap and the unconfirmed RTT adjustment for a
finite sample. The round-trip register shifts implement this saturation
for each negotiated exponent.

The independent expected source closure is
`trusted/frame-ack-partition-expected-65eda69/source.tar` at commit
`65eda693`, SHA-256
`ada3a7a60eba2b36eddc9557f47b8d9ebf4b459ab4f87cfc2cc563ea4ddd35c7`.
Lean 4.29.1 checked the eight portable theorems and the reference vectors.
The audited axiom closures use `propext`, `Classical.choice`, and
`Quot.sound`.
[Expected statements](../../lean/Expected/QuicFrameAck.lean)
[Portable proofs](../../lean/Proofs/QuicFrameAck.lean)

## Linked runners

The independently built runners at implementation commit `758ce968`
are identified by `trusted/artifacts-758ce96/runners.json`, SHA-256
`a21b8253b7d7465be53a2150011cb285642a7564a71330d690277e7dbb4bd313`.
The static receipt `integration/frame-ack-linked-758ce96.json`,
SHA-256 `d7c31956fd9283e9eaae9c90fade4c860e57c512d07d4f6134e58d956fdac7fa`,
records the executable mappings, parser bytes, instruction boundaries, one
incoming call from `quic_frames` and six direct outgoing calls. The
RISC-V record includes its two trailing fetch bytes. Older receipts for
`d473fdc` predate the separated packet-input ABI.

| Profile | Parser entry | Parser bytes | Runner SHA-256 |
|---|---:|---:|---|
| Linux ARM64 | `0x255de0` | 648 | `9b8f70973b1b310a4e0b495ac020ff7a5577c5ed81d0764d5d93d14facaf5cca` |
| Linux RISC-V | `0x5a050` | 512 | `22a8ef60c12d8d296843c0f174bbe690c0e45746b0c5c3ca6afc64cc7c04e672` |
| Linux x86-64 | `0x2456d0` | 743 | `c5e979466c158357dbcd350d8c19d14e68bc8dbd9cd081b9c78990bce808a18f` |
| macOS ARM64 | `0x100016510` | 648 | `e6fd5c9b4600ac6f9f4565323ad871ddc989accaf1e87d42b4160bcdd89d8148` |
| macOS x86-64 | `0x100016810` | 743 | `d62ffa17d1581efb3ae012ef55beee909bc8ade8cd014270b4d37c50b86e49fe` |
| Windows ARM64 | `0x14001f7c0` | 648 | `7b2d6d21cbce63324fd8ca7201fac0bbc14ad6fafef5bc7348ee0296836cec32` |
| Windows x86-64 | `0x140020ce0` | 743 | `8d6a8ecb8690810a5049fe0efd728141da26d328ddc7f7bdd4a2e3e263c71aca` |

Call site and destination byte offsets are relative to the parser entry.

| Callee | ARM64 | x86-64 | RISC-V |
|---|---:|---:|---:|
| `quic_v3` ACK header | 96 → −288 | 96 → −288 | 78 → −240 |
| `quic_space` | 124 → −18,896 | 131 → −18,560 | 96 → −16,368 |
| `quic_vget` first range | 264 → −52,096 | 288 → −50,880 | 210 → −44,208 |
| `quic_v2` additional range | 412 → −528 | 469 → −512 | 320 → −432 |
| `quic_v3` ECN counts | 524 → −288 | 612 → −288 | 406 → −240 |
| `quic_on_ack` | 564 → −15,344 | 667 → −15,216 | 444 → −13,248 |

## Runtime and fetched scope

Focused vectors passed on Linux x86-64, Linux ARM64 and RISC-V under QEMU,
and macOS ARM64 natively. Each valid fragmented case checks that the last
decoded range marks the oldest packet in recovery history. The checks also
exercise parsing from an unaligned cursor with a separate aligned packet
base. The macOS ARM64 executable core bytes were unchanged by symbol
globalization. Its retained log is
`quic-frame-ack-agent/macos-arm64-focused-758ce96/check.log`, SHA-256
`47d5186ae10e3cc3f2937c7524c53c77e8ef21185834c690887748a84737de4a`.
[Focused vectors](../../tests/runner/frame_ack_linux.c)
[Linux launcher](../../tests/runner/frame-ack-linux.sh)

All three ARM64 images contain the verified 16-byte delay-scaling sequence
at offset 164. The fetched theorem executes the four instructions there,
leaves the saturated delay in x9 and preserves memory and the stack
pointer. It assumes already-loaded input registers, an exponent at most
20, a running machine, and the observed executable mapping at the block.
The following scratch write is outside the theorem.
[ARM64 model](../models/quic-frame-ack-arm64-delay.md)
[ARM64 proof](../../lean/Proofs/QuicFrameAckARM64Delay.lean)

The full parser `equal` proof remains open. The portable theorems require
composition with decoder consumption, machine execution, range publication,
the caller's ownership assumptions, and the reached recovery body. The
checked call targets establish linked identity for the recorded edges.
Their complete fetched executions and composition are pending, including
`quic_v3` and `quic_on_ack`.

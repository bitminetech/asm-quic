# quic_v2 development evidence

The core ABI takes an aligned wire buffer, an independently established byte
extent and an exclusive 24-byte output. It returns status 2 for a truncated
first or second encoding and preserves that output. On success it publishes
the two values and their combined width. [Function contract](../reference/packets.md#function-quic_v2)

## Portable reference

The [reference](../../lean/Reference/QuicV2.lean) composes two single-varint
decodes at ETHLIB commit `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. It accepts
1-, 2-, 4- and 8-byte encodings, including non-minimal widths. The staging
proof shows that copying up to eight bytes at the second cursor preserves
the pair result, and that a caller's sixteen-byte prefix preserves it as
well. It also proves publication rollback as a relation on the output
fields and bounds successful consumption by the original available input.
[Expected statements](../../lean/Expected/QuicV2Reference.lean)
[Proofs](../../lean/Proofs/QuicV2Reference.lean)

The candidate-free statement commit is
`ec0844a18a58c9835745d83a3833f0bdab7e5cca`. Its independently supplied archive
`trusted/v2-reference-expected-ec0844a/source.tar` has SHA-256
`5413cf917072279e0b3e60f03301e5fb78f5936b655ce6d1104c694a7af0f01f`.
The corresponding portable OLean archive in
`quic_v2/reference-expected-ec0844a/reference-expected.tar.gz` has SHA-256
`f14074a2098db30b207212fc712debfaa1da9544e47b3db44a75bf5ddd72e950`.
Lean 4.29.1 checked four declaration providers and exact expected types.
Their axiom closures used `propext`, `Classical.choice` and `Quot.sound`.
Three fresh kernel replays of the portable closure passed.
[Expected source roster](../../tests/verification/v2-reference-expected-sources.txt)

## Exact linked runners

The independently built development manifest
`trusted/artifacts-d181817/runners.json` has SHA-256
`d5da6e13f5478ed6b836956f7ca548a85b69544e801cd53d1bc2bb1de53e7134`
at source commit `d181817de225aaaf78ae1439174727d881203616`. Each runner
passed the exact body, executable mapping and relocation checks. Each
has seven direct incoming calls, distributed across `quic_frames` (4),
`quic_v3` (1), `quic_frame_ack` (1) and `quic_frame_new_cid` (1). Both
nested calls target the exact checked `quic_vget` leaf body. All nine
call instructions and first continuation instructions are protected in
the static check. The RISC-V check also protects the two following bytes
at the end of each body. The independently sealed inputs are under
`trusted/v2-images-d181817` and `trusted/v2-callee-vget-images-d181817`.
[Linked checker](../../tests/verification/check_v2_linked.py)

| Profile | Entry | Runner SHA-256 |
|---|---|---|
| Linux ARM64 | `0x2523f0` | `b299f97a0f2a5360c5a85af4673c6022ac127bf90b46e394a98766e88526a0b3` |
| Linux RISC-V | `0x56b60` | `b22c27ccc0ec03aa9f5a167a5825b14426288332c59e9dbede8758924c07b0ae` |
| Linux x86-64 | `0x242680` | `fb41148227a49159cf96a3288cc68eaf62dd3e2664e0483c0aec90634c16f6b6` |
| macOS ARM64 | `0x100013110` | `b3269d12fa41f0a8b248c34a3a5b68f182bd934aedc47fd514e12a68f59562c0` |
| macOS x86-64 | `0x100013d50` | `6e3b1da03bb9d74076396c3cfe01b29f7be308af4efbca73fd319b7db0f4a24a` |
| Windows ARM64 | `0x14001c000` | `7c93f34a5bf40e43b16cbfb7bf199b3366615d5be82ad11235a05cc0ab113cf1` |
| Windows x86-64 | `0x14001e040` | `e1237bf5793933110251daf6871f8e99f163b84ca2d2230bc29487109e91e0b7` |

## Runtime

Linux x86-64 and macOS ARM64 ran natively. Linux ARM64 and RISC-V ran
under QEMU user mode. Each integrated runner passed 1,843 vectors and
12 scenarios. Each focused harness passed 104,449 cases using the exact
pair and leaf bodies at the original relative displacement. Cases cover
all width pairs, minimum and maximum field values, accepted non-minimal
encodings, trailing bytes, every available prefix through 24 bytes,
read-only input, an inaccessible zero-byte pointer and surrounding output
sentinels. The runtime and linked logs are under `quic_v2/run` in the
development root. Windows and macOS x86-64 runtime execution remains open.
[Focused harness](../../tests/runner/v2_image_vectors.c)

## ARM64 fetched execution

The fetched prologue proof checks all seven instructions from the linked
entry through byte 28. It records the six saved register pairs, the new
frame pointer and the exact private frame writes.
[Prologue](../../lean/Proofs/QuicV2ARM64Prologue.lean)

The [first-call model](../../lean/Models/QuicV2ARM64.lean) begins after
the prologue has saved its registers. The first-call proof
covers bytes 28 through 51, including the actual branch target and return
continuation. The first-leaf proof applies the checked decoder proof to
the first nested call, with explicit leaf image, alignment, extent,
separation and permission premises. It concludes at body byte 52 with
the decoder status and the reference private output. The first-truncated
proof then follows the actual early branch and seven epilogue instructions,
returning status 2, preserving memory and reading the saved registers
and caller continuation from the frame under its stated premises.
[First call](../../lean/Proofs/QuicV2ARM64FirstCall.lean)
[First leaf](../../lean/Proofs/QuicV2ARM64FirstLeaf.lean)
[Truncated first field](../../lean/Proofs/QuicV2ARM64FirstTruncated.lean)

The staging loop proof checks all five fetched instructions per iteration
and composes them for one to eight bytes. It identifies the exact source
and destination spans and records each access. The second-call proof
checks the four instructions through the second nested branch. The
second-leaf proof applies the checked decoder to the staged input and
returns to body byte 144 with the private result and status.
[Staging loop](../../lean/Proofs/QuicV2ARM64CopyLoop.lean)
[Second leaf](../../lean/Proofs/QuicV2ARM64SecondLeaf.lean)

From body byte 144 after a successful decode, the publication proof
checks both value stores and the consumed-byte store through entry to the
epilogue at byte 200. The epilogue proof checks all seven restore and
return instructions. The second-field rejection proof follows the
failure branch from byte 144 through that epilogue and returns status 2
with unchanged memory relative to the second-leaf return state.
[Publication](../../lean/Proofs/QuicV2ARM64Publish.lean)
[Epilogue and second-field rejection](../../lean/Proofs/QuicV2ARM64Reject.lean)

The candidate-free ARM64 archive
`trusted/v2-arm64-scoped-expected-8750f85/source.tar` has SHA-256
`f127cf7e372c6049d35b562c4283a54a67c7bf733d60e05024d440d3192ec6ad`.
The compact OLean archive under
`quic_v2/arm64-scoped-8750f85/scoped-expected.tar.gz` has SHA-256
`2ddbe154039b939a42543f6607bf11a58957992f1699a5b101c945caa5ec2a01`.
Ten scoped theorem types and declaration providers matched this seal.
Their only axioms are `propext`, `Classical.choice` and `Quot.sound`.
Three fresh kernel replay roots each passed for
`QuicV2ARM64FirstTruncated`, `QuicV2ARM64CopyLoop`,
`QuicV2ARM64SecondLeaf` and `QuicV2ARM64Publish` at candidate
`68c3164`, using the pinned ARM64 semantics and Lean 4.29.1.
[ARM64 expected source roster](../../tests/verification/v2-arm64-scoped-expected-sources.txt)

A full machine-code `equal` claim remains open. ARM64 still needs
composition across the remaining transitions
from function entry, including the full frame, rollback and public
trace claims. Machine-code execution proofs on x86-64 and RISC-V remain
open. The proof marks remain empty.

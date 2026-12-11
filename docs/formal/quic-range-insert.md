# Range insertion development evidence

The [range-insertion requirements](../reference/recovery.md#function-quic_range_insert)
define two read-only input words and an exclusive portable state borrow.
A rejected call returns status 2 and preserves the entire state. A full
append succeeds without writing state.

## Checked reference and artifacts

The local [reference](../../lean/Reference/QuicRangeInsert.lean) implements
bounded absolute ranges for the received packet bookkeeping in RFC 9002
Appendix A.2. The ETHLIB source at
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` covers wire ACK ranges, whose
fields are gap and length. The singleton insertion, tail eviction and
portable array layout follow the local requirements. [RFC 9002 Appendix A.2](https://www.rfc-editor.org/rfc/rfc9002#appendix-A.2)

The [reference proof](../../lean/Proofs/QuicRangeInsertReference.lean)
establishes agreement between the reverse-copy loop and the independent byte
result, the whole-memory frame, and the status of the two caller-selected
indices. The statement provider was frozen separately and checked with Lean
4.29.1, the allowed-axiom audit, and `leanchecker --fresh`.
[Reference replay](../../tests/verification/replay_range_insert_reference.sh)

The assembly revision is `8fe8dbe51f60700d16a0edc66fe37ff9ce32c5ef`.
The independent runner manifest has SHA-256
`3cdde7acf80cd00dda4de80b6ac3cf39d6d7e3cd7cb3ecf06e975f6dad09c0e0`.
The linked report has SHA-256
`1e39770a71ea347ca190ad48eddb10f18b414352c6e0bb686fa9b6f558f60fa4`.
The comparison uses the decoder identified in that manifest and checks the
unique non-writable executable mapping, relocation exclusion, linked leaf
instructions, and the shared preparation, call, and continuation.
[Linked checker](../../tests/verification/check_range_insert_linked.py)

| Development runner | Leaf entry | Call site |
| --- | --- | --- |
| Linux ARM64 | `0x250630` | `0x250600` |
| Linux RISC-V | `0x55140` | `0x55118` |
| Linux x86-64 | `0x240100` | `0x2400e3` |
| macOS ARM64 | `0x1000113d0` | `0x1000113a0` |
| macOS x86-64 | `0x100011850` | `0x100011833` |
| Windows ARM64 | `0x14001a2c0` | `0x14001a290` |
| Windows x86-64 | `0x14001bb40` | `0x14001bb23` |

The verified decode obligations cover ARM64 and x86-64 fetches of the
loaded leaf instructions and the RISC-V Sail decode, instruction
partition, and fetch extent. The exported Lean bytes matched all three
sealed leaf images. [Decode replay](../../tests/verification/replay_range_insert_decode.sh)

The additional fetched ARM64 theorems cover argument validation, both
return statuses, full-array discard, one reverse-copy iteration, and the
final singleton and count stores. The RISC-V mapped-fetch theorem checks
actual Sail fetch and expansion when the stable RAM mapping supplies the
required granules.
[Extended replay](../../tests/verification/replay_range_insert_extended.sh)

## ARM64 linked equality

The Linux, Windows and macOS `equal` theorems connect the complete
fetched leaf to the independent byte reference. They check the core ABI
return, whole-memory frame and public dependence of the architectural
trace, with at most 122 retired instructions. The development replay
checks the frozen statements, permitted axioms and fresh kernels, and
compares the loaded leaf, caller suffix and continuation with each
independently built ARM64 executable. [ARM64 proof](../../lean/Proofs/QuicRangeInsertARM64Baseline.lean) [ARM64 replay](../../tests/verification/replay_range_insert_arm64_equal.sh)

## Runtime

Focused independent boundary vectors passed on Linux ARM64 and RISC-V in
QEMU and on native Linux x86-64. They cover every count and index from 0
through 13, oversized words, zero and nonzero packet number patterns, the
two caller preparation paths, and a byte-identical append to a full array.
Integrated runners passed on those three Linux targets and native macOS
ARM64. [Focused vectors](../../tests/runner/range_insert.c)

## Remaining claims

The x86-64 and RISC-V development proofs still require whole-call
refinement, including ABI and architectural trace.
The verified caller arithmetic assumes that the receiver maintains the
bounded active count and scan invariant. The proofs do not yet discharge
entry, lease, ABI and commit obligations for the enclosing receiver.
Runtime delivery, mapping and hardware timing remain environment premises.

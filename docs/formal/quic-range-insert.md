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

## Linked development equality

The seven `equal` theorems cover execution from the loaded L0 entry to the
shared continuation in `quic_recv_pn`. They check the return status and ABI,
refinement to the independent byte result, rollback, whole-memory frame,
and the public dependence of the architectural trace.

| ISA | Profiles | Theorem namespace | Frozen statements | Retirement bound | Replay |
| --- | --- | --- | --- | --- | --- |
| ARM64 | Linux, Windows, macOS | `Quic.RangeInsert.ARM64` | [Expected](../../lean/Expected/QuicRangeInsertARM64Baseline.lean) | 122 | [ARM64 replay](../../tests/verification/replay_range_insert_arm64_equal.sh) |
| x86-64 | Linux, Windows, macOS | `Quic.RangeInsert.X86_64` | [Expected](../../lean/Expected/QuicRangeInsertX86Baseline.lean) | 144 | [x86-64 replay](../../tests/verification/replay_range_insert_x86_equal.sh) |
| RV64GC | Linux | `Quic.RangeInsert.RISCV64` | [Expected](../../lean/Expected/QuicRangeInsertRISCV64Baseline.lean) | 120 | [RISC-V replay](../../tests/verification/replay_range_insert_riscv_equal.sh) |

The theorem suffix is `linux_equal`, `windows_equal`, or `macos_equal`
for the corresponding profile. Each replay checks the independently frozen
statement and permitted axioms, runs `leanchecker --fresh`, and compares
the modeled leaf, caller suffix and return continuation against the
independently linked executable.

The final RISC-V statement is `Quic.RangeInsert.RISCV64.LinuxExpected`,
frozen at `db3518e44c98b495e4c7e3610bf6232e62c1616a`. Its seal has SHA-256
`1816a1b7586d379dc98b724abcd42afc5255b6076f9525609c6a77dd52e0ac32`.
The replay matches the 88-byte ELF leaf, the 16-byte caller setup, the
4-byte JAL and the 4-byte continuation at `0x5511c`. The development log
`quic_range_insert/riscv-equal-replay.log` has SHA-256
`98e372b85ee57d81d0e144ca6a03288002827bc1d4dc690dd5fe5df4985f7517`.
[RISC-V proof](../../lean/Proofs/QuicRangeInsertRISCV64Baseline.lean)

Development evidence is recorded here. Official CI results remain unchecked.

## Runtime

Focused independent boundary vectors passed on Linux ARM64 and RISC-V in
QEMU and on native Linux x86-64. They cover every count and index from 0
through 13, oversized words, zero and nonzero packet number patterns, the
two caller preparation paths, and a byte-identical append to a full array.
Integrated runners passed on those three Linux targets and native macOS
ARM64. [Focused vectors](../../tests/runner/range_insert.c)

## Remaining caller and deployment obligations

The enclosing receiver must establish the bounded active count and scan
invariant at both incoming paths. Its proof must establish the aligned
input-word leases, the exclusive space borrow, core ABI entry, and the
receiver's own state updates, commit and delivery ordering. The linked
checks bind the shared static caller suffix and continuation.

Deployment must establish the actual loader mapping and executable-byte
integrity. Linux RISC-V also assumes stable mapped RAM and a contiguous
physical state extent. The timing claim uses the architectural event trace
with public event costs. Runtime delivery and hardware timing remain
environment premises.

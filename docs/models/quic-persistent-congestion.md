# `quic_persistent_congestion` development evidence

The reference defines persistent congestion directly over the packet history
and proves that the maximum qualifying span captures the same decision.
The assembly compares a supplied 64-bit span against the unbounded RFC
duration through checked arithmetic. Each fetched execution proof covers
overflow, the strict threshold, both variance-floor paths, and the full
memory and ABI return state. [RFC 9002 §5.2](https://www.rfc-editor.org/rfc/rfc9002.html#section-5.2)
[RFC 9002 §7.6](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.6)
[Appendix B.8](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-B.8)
[Lean reference](../../lean/Reference/QuicPersistentCongestion.lean)

| ISA | Exact fetched execution proof | Leaf bytes | Maximum retired instructions |
| --- | --- | ---: | ---: |
| x86-64 | [X86_64.executes](../../lean/Proofs/QuicPersistentCongestionX86_64.lean) | 108 | 25 |
| ARM64 | [ARM64.executes](../../lean/Proofs/QuicPersistentCongestionARM64Execution.lean) | 108 | 27 |
| RV64GC | [RISCV64.executes](../../lean/Proofs/QuicPersistentCongestionRISCV64Execution.lean) | 130 | 39 |

The x86-64 model uses its reviewed local decoder. ARM64 uses the pinned
Arm64 instruction model. RV64GC uses pinned Sail fetch and decode, standard
base-instruction expansions for the compressed instructions used here, and
ordinary user RAM with stable translation and a protected footprint. The
RV64GC fetch extent includes the two following bytes `01 00`. The proofs
were checked with Lean 4.29.1. The execution theorems use `propext`,
`Classical.choice` and `Quot.sound`.

## Direct caller boundary

The independently extracted development runner bytes from revision
`12fe884` cover the setup instructions, direct call, leaf entry and return
continuation. The runner manifest SHA-256 is
`70acafaa1a937c6ac1aecc9eb4c0fb8f1b7dfb8a7974fc008bd1646b9629afe2`.
The linked measurement report SHA-256 is
`4e4af1c076a740b6a31d93f5ee4291448eb026a1555cca65b6573e10e4cbbde0`.
The direct call reaches the measured leaf under the common-slide loader
rule. The ABI entry binds its return to the first instruction after the
call. [Expected statements](../../lean/Expected/QuicPersistentCongestionLinked.lean)
[Linked execution proofs](../../lean/Proofs/QuicPersistentCongestionLinked.lean)

| Profile | Linked leaf entry | Caller theorem |
| --- | ---: | --- |
| Linux x86-64 | `0x2415f0` | `Quic.PersistentCongestion.Linked.linux_x86` |
| Windows x86-64 | `0x14001cff0` | `Quic.PersistentCongestion.Linked.windows_x86` |
| macOS x86-64 | `0x100012d00` | `Quic.PersistentCongestion.Linked.macos_x86` |
| Linux ARM64 | `0x251ac0` | `Quic.PersistentCongestion.Linked.linux_arm` |
| Windows ARM64 | `0x14001b790` | `Quic.PersistentCongestion.Linked.windows_arm` |
| macOS ARM64 | `0x1000128a0` | `Quic.PersistentCongestion.Linked.macos_arm` |
| Linux RV64GC | `0x562d0` | `Quic.PersistentCongestion.Linked.linux_rv` |

The caller theorems assume the detector supplies the exact span derived from
the connection-wide batch history. They prove status zero, the three
specified writes on persistent congestion, unchanged whole memory on the
other outcome, and return to the measured continuation. The detector owns
the proof that its summary includes the relevant acknowledged packets in all
packet-number spaces.

## Section 8 development baseline

The canonical trace contains the exact instruction sites and data addresses
for each path. The admitted caller treats the addresses and reached branch
decisions as public. Those decisions are the variance bound, the variance
floor, the four checked additions, and the final span comparison. The latest
RTT and prior contents of the output fields do not affect the trace. For a
fixed platform history, retire charge, and event-cost function, equal public
observations imply equal modeled duration. [Trace contract](../../lean/Expected/QuicPersistentCongestionTrace.lean)

The admitted buffers cover the connection and the borrowed read-only span.
The x86-64 envelope includes the return-slot read. The memory proof
partitions the code, span, stack, and writable field accesses, and preserves
every byte outside the three output words. On RV64GC the frame is stated
over backing physical bytes and uses the ordinary-RAM mapping and
protected-footprint premises. The caller holds the exclusive write lease
until return. The leaf makes no outgoing calls or OS operations and retains
no borrowed state. [Section 8 conditions](../../lean/Expected/QuicPersistentCongestionBaseline.lean)

The [baseline proof](../../lean/Proofs/QuicPersistentCongestionBaseline.lean)
registers the seven `equal` statements for development runners from
`12fe8844b41f70c02a5a9f4f9b4ff2cdab105f3c`. The registration assumes a
valid loaded entry and the exact 8-byte summary. The detector's derivation
of the summary remains its own proof obligation.

The guarded replay checked the statement provider, exact expected type, and
axiom closure for each profile under Lean 4.29.1. Fresh kernel replay passed
with the same seven runner images and independently sealed expected sources.
The proof candidate is `a1d8aea5e715bf79504672b997fe1cbb19e9733c`. The
candidate archive SHA-256 is
`e5d43e8efa464a41b2e1893812101c3a63c3c438c6aa4185e51a8e8e9d7bc2af`.
The replay log SHA-256 is
`e046d94a824674e7d282a8ecdbe2fb9c01e335bf66e305cfe1946a59b2a48758`.

| Target architecture | Linux | Windows | macOS |
| --- | --- | --- | --- |
| x86-64 | `linux_x86_equal` | `windows_x86_equal` | `macos_x86_equal` |
| ARM64 | `linux_arm_equal` | `windows_arm_equal` | `macos_arm_equal` |
| RV64GC | `linux_rv_equal` | — | — |

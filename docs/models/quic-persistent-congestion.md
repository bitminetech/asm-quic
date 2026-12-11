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

The full section 8 development baseline also requires exact architectural
observations and allowed-access partitions, disclosure and timing proofs
under a stated public input contract, and classification of resources and
effects. The scoped execution and linked theorems above establish functional
results and ABI behavior. The complete section 8 baseline remains pending.

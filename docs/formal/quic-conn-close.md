# quic_conn_close verification

The [Lean reference](../../lean/Reference/QuicConnClose.lean) uses the
repository's connection layout and local close requirements. The transition
enters closing and queues CONNECTION_CLOSE as described in
[RFC 9000 §10.2.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-10.2.1).
It composes the [close timer reference](quic-close-timer.md) and the
application-data PTO arithmetic in
[RFC 9002 §6.2.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.1).
The repository pins EthLib QUIC varint definitions at
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.

The proof covers the idempotent return for every lifecycle value at or above
closing, the transition with a zero stored reason, and the transition that
preserves a recorded nonzero reason. It establishes the return status,
connection and stack memory results, ABI preservation, instruction and
data-access trace, and the absence of system calls and pending memory
accesses. The transition tail-branches to the checked `quic_close_timer`
with the original return address. That routine calls the checked uncapped
`quic_pto_period` before returning to the close caller. The composition bounds
the trace by 75 modeled instructions on ARM64 and x86-64 and 83 on RISC-V.

The trace depends on the public load addresses, lifecycle state, stored
reason's zero test, clock, and timing words. Caller ownership, stable readable
inputs, disjoint memory, and the core ABI are entry assumptions. Linux RISC-V
also uses stable ordinary RAM mappings and physical access grants. The
incoming link identifies each caller continuation. The caller is trusted to
establish the entry assumptions. The timing result concerns architectural
traces and their modeled costs.

## Linked execution

The [connection checker](../../tests/verification/check_connection_transitions.py)
checks the four incoming calls from packet processing, dial and local close.
It compares the entry address, each instruction, call and continuation
to the registered bytes, checks executable mappings and excludes fixups.
The timer inherits the original return address. The timer branch and its
nested PTO call must match the checked proofs in the same target build.
The baseline also proves uniqueness of the fetched trace and result for
both an immediate return and a transfer through the timer.

## Development baseline

The registered proof ID is `equal`. The runner profiles use the core ABI.

| Profile | Expected statement | Theorem in `Quic.ConnClose` |
| --- | --- | --- |
| Linux ARM64 ELF | [`LinuxBaseline`](../../lean/Expected/QuicConnCloseARM64Baseline.lean) | [`ARM64.linux_baseline_equal`](../../lean/Proofs/QuicConnCloseARM64Baseline.lean) |
| macOS ARM64 Mach-O | [`MacosBaseline`](../../lean/Expected/QuicConnCloseARM64Baseline.lean) | [`ARM64.macos_baseline_equal`](../../lean/Proofs/QuicConnCloseARM64Baseline.lean) |
| Windows ARM64 PE | [`WindowsBaseline`](../../lean/Expected/QuicConnCloseARM64Baseline.lean) | [`ARM64.windows_baseline_equal`](../../lean/Proofs/QuicConnCloseARM64Baseline.lean) |
| Linux x86-64 ELF | [`LinuxBaseline`](../../lean/Expected/QuicConnCloseX86_64Baseline.lean) | [`X86_64.linux_baseline_equal`](../../lean/Proofs/QuicConnCloseX86_64Baseline.lean) |
| macOS x86-64 Mach-O | [`MacosBaseline`](../../lean/Expected/QuicConnCloseX86_64Baseline.lean) | [`X86_64.macos_baseline_equal`](../../lean/Proofs/QuicConnCloseX86_64Baseline.lean) |
| Windows x86-64 PE | [`WindowsBaseline`](../../lean/Expected/QuicConnCloseX86_64Baseline.lean) | [`X86_64.windows_baseline_equal`](../../lean/Proofs/QuicConnCloseX86_64Baseline.lean) |
| Linux RISC-V RV64GC ELF | [`LinuxBaseline`](../../lean/Expected/QuicConnCloseRISCV64Baseline.lean) | [`RISCV64.linux_baseline_equal`](../../lean/Proofs/QuicConnCloseRISCV64Baseline.lean) |

The Expected statements were compiled from independently archived source
before the providers. Each provider and its local proof dependencies were
replayed with Lean 4.29.1 at trust level 0 against the pinned ISA model
caches. The resulting declarations use only `propext`, `Classical.choice`,
and `Quot.sound`. The audit checked the registered types and the exact close,
timer, PTO, and incoming call and continuation bytes for both runner builds.

| Expected closure | Commit | Source archive SHA-256 |
| --- | --- | --- |
| Standalone runner | `c9c99cc6` | `a0fb9cd399cb91f358d8c00e80e54bb4c1dbec3f98a7d657e92c1fdeb38b9ccb` |
| Standalone and combined runners | `16a9a865` | `875a037e80e499561c17072f4e799a900b1d783e392455bba3403feab116e746` |

The replay also used the independently archived uncapped PTO source
with SHA-256
`788a35d7c0d9aafc6597bcda973fe1cce7abc590a83a89ad46b4412ce14edd29`.

| Final replay | Log SHA-256 |
| --- | --- |
| ARM64 | `f44f3b09594f5949522ebd523ac5fb3ff7e7a9bf19ffd5e193d49dc3b372dd8d` |
| x86-64 | `d6569f33140ceef623243c7fa78349cd0ef17855ba7229116b4de7050c8838df` |
| RISC-V | `cb29d991bfd31fdc6a3e23903c57f47abb237b398c1d2ed2ec64473381982120` |

## Linked runners

The [linked Expected statement](../../lean/Expected/QuicConnCloseLinked.lean)
records the close and timer entry addresses, the timer's PTO call and callee,
and the four incoming calls and their continuations in each runner. ELF
profiles use the fixed link addresses. Mach-O and PE profiles use the
profile's common page-aligned slide. The loader and trusted caller must supply
the declared mappings and bytes. The linked receipt uses the pinned
development assembler and linker manifest and LLVM symbol and disassembly
tools. The combined close, timer, and PTO instruction images match the
standalone images.

| Runner source | Runner manifest SHA-256 | Full linked receipt SHA-256 |
| --- | --- | --- |
| Standalone `fff92a52` | `a986ac86ae6008c6da28f10fbed52c199ad593ec0ad53c842526a886f0f18e95` | `d7236449c2df4fb57c7523fe37b7e969daf078bb9aa729b2cbad749fae068148` |
| Combined `b4d795d8` | `2fe5866cac494b21d8dfdc09642dbb81cc080915d865813af398a330d8340d53` | `b6085d6cba2fe9a1f0a0675042efe3f717153c7492955106e3f6eb2589adef11` |

The three standalone Linux runners and the native macOS ARM64 runner passed
the full application runner and 41,120 focused close cases per runner. The
focused cases use an independent widened-integer timing oracle and compare
the entire connection record, unchanged inputs, and guard words. The same
41,120 inputs passed the frozen Lean connection transition reference.

The focused runner source SHA-256 is
`14451abd19dbd329fd22f59752f2d52640761f6efd5d9d34e4554d002f1ef033`.
The Lean reference result log SHA-256 is
`ed1abb17bdd7422ce07efbe4534af6fc7acffd27bb0d5fc03dab1f76c3468eb2`.

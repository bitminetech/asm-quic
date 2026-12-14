# quic_phase_start verification

## Current linked execution

The [expected placements](../../lean/Expected/QuicPhaseStartLinked.lean)
and [entry requirements](../../lean/Expected/QuicPhaseStartBaseline.lean)
cover the calls from packet processing and key update. The
[timer verifier](../../tests/verification/check_timer_calls.py) compares
both continuations and the exact nested call with the checked uncapped
PTO in the same linked runner. The proof establishes the unique trace and
output for the bounded number of fetched instructions.

The [local reference](../../lean/Reference/QuicPhaseStart.lean) copies the Application Data space's next packet number and records the previous receive-key deadline. The deadline is the monotonic clock snapshot plus three Application Data PTO periods using the connection's current backoff count. The last finite timestamp is `2^64 - 2`. The [arithmetic proof](../../lean/Proofs/QuicPhaseStartArithmetic.lean) covers an unrepresentable uncapped PTO, overflow while adding the three periods and the reserved timestamp. [RFC 9001 §6.5](https://www.rfc-editor.org/rfc/rfc9001.html#section-6.5) covers previous receive-key retention. [RFC 9002 §6.2.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.1) defines the PTO.

The [function requirements](../reference/tls.md#function-quic_phase_start) and [registered contract](../../lean/Expected/QuicPhaseStartContract.lean) describe the connection layout and the two published words. The EthLib pin is `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The internal layout and recovery timer use a local reference.

## Development baseline

The proof ID is `equal`. Each theorem covers the exact linked core ABI entry, both caller continuations, the nested checked uncapped PTO, the reference result and the instruction and memory-access trace. The trace depends on the public addresses, clock and PTO inputs. The modeled bound is 59 instructions for x86-64 and ARM64, and 66 for RISC-V, including the PTO call.

| Profile | Expected | Checked theorem in `Quic.PhaseStart` |
| --- | --- | --- |
| Linux x86-64 ELF | [`LinuxBaseline`](../../lean/Expected/QuicPhaseStartX86_64Baseline.lean) | [`X86_64.linux_baseline_equal`](../../lean/Proofs/QuicPhaseStartX86_64Baseline.lean) |
| macOS x86-64 Mach-O | [`MacosBaseline`](../../lean/Expected/QuicPhaseStartX86_64Baseline.lean) | [`X86_64.macos_baseline_equal`](../../lean/Proofs/QuicPhaseStartX86_64Baseline.lean) |
| Windows x86-64 PE | [`WindowsBaseline`](../../lean/Expected/QuicPhaseStartX86_64Baseline.lean) | [`X86_64.windows_baseline_equal`](../../lean/Proofs/QuicPhaseStartX86_64Baseline.lean) |
| Linux ARM64 ELF | [`LinuxBaseline`](../../lean/Expected/QuicPhaseStartARM64Baseline.lean) | [`ARM64.linux_baseline_equal`](../../lean/Proofs/QuicPhaseStartARM64Baseline.lean) |
| macOS ARM64 Mach-O | [`MacosBaseline`](../../lean/Expected/QuicPhaseStartARM64Baseline.lean) | [`ARM64.macos_baseline_equal`](../../lean/Proofs/QuicPhaseStartARM64Baseline.lean) |
| Windows ARM64 PE | [`WindowsBaseline`](../../lean/Expected/QuicPhaseStartARM64Baseline.lean) | [`ARM64.windows_baseline_equal`](../../lean/Proofs/QuicPhaseStartARM64Baseline.lean) |
| Linux RISC-V RV64GC ELF | [`LinuxBaseline`](../../lean/Expected/QuicPhaseStartRISCV64Baseline.lean) | [`RISCV64.linux_baseline_equal`](../../lean/Proofs/QuicPhaseStartRISCV64Baseline.lean) |

The providers replayed against independently archived Expected source closures and pinned ISA models under Lean 4.29.1 at trust level 0. The statement assignments and fresh kernel checks succeeded and used only `propext`, `Classical.choice` and `Quot.sound`. The correspondence of the local reference to the informal requirements uses the assumed independent review.

| Expected closure | Commit | Source archive SHA-256 |
| --- | --- | --- |
| Local reference and contract | `21525e78` | `246c4d5f0164307729ca8010a13218aa4a57cd776cbe29b25233694c445c3af3` |
| x86-64 | `c99f45ba` | `3f2ba5fbea277176e7a89ffe040846e68c667befbbd2f7eaf2cd19c7dc58e922` |
| ARM64 | `b2f8c809` | `4a9ace2fdd06538e344bcff09a08190d171f5d87f14dead026673d6031294629` |
| RISC-V | `03948f5e` | `f3492136c7128956e6a36d16b8369e236b9f38d3a75f090f0280f617267fdac1` |

## Linked runners

The integrated runner source commit is `b4d795d8d3ae7f69ce9517b4b60cda56e39898e9`. The manifest SHA-256 is `2fe5866cac494b21d8dfdc09642dbb81cc080915d865813af398a330d8340d53`. The linked receipt SHA-256 is `c50ab94e073c490235756a0df411ff0828f039550c50efacf62d6176fd8dd303`. The receipt checks both caller sites and their continuations, each complete phase-start image, the nested branch and its continuation and the exact [checked uncapped PTO](quic-pto-period.md) as linked at each target.

| Runner | Phase Start | PTO call | PTO entry |
| --- | --- | --- | --- |
| linux-arm64 | `0x259510` | `0x259534` | `0x251560` |
| linux-riscv64 | `0x5d0f0` | `0x5d108` | `0x561c0` |
| linux-x86_64 | `0x248fe0` | `0x24900e` | `0x2410f0` |
| macos-arm64 | `0x100019dc0` | `0x100019de4` | `0x100011e10` |
| macos-x86_64 | `0x10001a220` | `0x10001a24e` | `0x100012330` |
| windows-arm64 | `0x140023070` | `0x140023094` | `0x14001b0c0` |
| windows-x86_64 | `0x1400246f0` | `0x14002471e` | `0x14001c800` |

The [linked statement](../../lean/Expected/QuicPhaseStartLinked.lean) uses a common load slide. The runner checks rely on the binary extraction, decoding and comparison tools. Execution relies on the modeled ISA, loaded code and addresses matching the authenticated image, and the caller meeting the ABI, layout, ownership and memory-permission conditions. The RISC-V proof uses ordinary Linux RAM grants and covers the architectural register and physical-memory frame.

The Linux x86-64, ARM64 and RISC-V development runners and native macOS ARM64 runner passed the application suites and 5,062 focused cases each. The focused cases check status and the two word updates with adjacent and unchanged memory, and exercise backoff, PTO overflow and saturation. The focused C source SHA-256 is `7f4b22f6e29534532728c19b764c1d3a943a063a0a11cf25a45baa6a59347412`. The same 5,062 generated vectors matched the Lean reference. The text vector SHA-256 is `baefe58a8618f337bf4d1a13a9d3f1e3adae68ce9f51e380638d779f63cf7385`.

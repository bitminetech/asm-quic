# quic_conn_drain verification

The [local Lean reference](../../lean/Reference/QuicConnDrain.lean) defines the
connection transition described in the function requirements and
[RFC 9000 §10.2.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-10.2.2).
The pinned EthLib import at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` provides
QUIC varint definitions. The drain transition uses the local connection layout
and composes the existing [close timer reference](quic-close-timer.md), whose
PTO arithmetic follows [RFC 9002 §6.2.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.1).

The proofs cover the already-draining return, the closing transition that
preserves the local error, and the earlier-state transition that records the
peer error. They prove the return status, ABI preservation, reference memory
result, and the architectural instruction and data-access trace for each
path. On the transition paths it composes the checked `quic_close_timer` and
uncapped `quic_pto_period` at the exact linked targets. The drain branches
directly to the timer with the caller's return address intact. The trace and its
modeled cost depend on the public addresses, lifecycle state, clock and
timing inputs. The RISC-V statement uses its ordinary Linux RAM grants and
proves the modeled register and physical-memory frame.

## Linked execution

The [connection checker](../../tests/verification/check_connection_transitions.py)
checks the two incoming calls from packet processing and close-frame handling.
It compares the entry address, each instruction, call and continuation
to the registered bytes, checks executable mappings and excludes fixups.
The timer inherits the original return address. The timer branch and its
nested PTO call must match the checked proofs in the same target build.
The baseline also proves uniqueness of the fetched trace and result for
both an immediate return and a transfer through the timer.

## Development baseline

The registered proof ID is `equal`. Each theorem uses the library core ABI
inside its listed development runner format.

| Profile | Expected statement | Checked theorem in `Quic.ConnDrain` |
| --- | --- | --- |
| Linux ARM64 ELF | [`LinuxBaseline`](../../lean/Expected/QuicConnDrainARM64Baseline.lean) | [`ARM64.linux_baseline_equal`](../../lean/Proofs/QuicConnDrainARM64Baseline.lean) |
| macOS ARM64 Mach-O | [`MacosBaseline`](../../lean/Expected/QuicConnDrainARM64Baseline.lean) | [`ARM64.macos_baseline_equal`](../../lean/Proofs/QuicConnDrainARM64Baseline.lean) |
| Windows ARM64 PE | [`WindowsBaseline`](../../lean/Expected/QuicConnDrainARM64Baseline.lean) | [`ARM64.windows_baseline_equal`](../../lean/Proofs/QuicConnDrainARM64Baseline.lean) |
| Linux x86-64 ELF | [`LinuxBaseline`](../../lean/Expected/QuicConnDrainX86_64Baseline.lean) | [`X86_64.linux_baseline_equal`](../../lean/Proofs/QuicConnDrainX86_64Baseline.lean) |
| macOS x86-64 Mach-O | [`MacosBaseline`](../../lean/Expected/QuicConnDrainX86_64Baseline.lean) | [`X86_64.macos_baseline_equal`](../../lean/Proofs/QuicConnDrainX86_64Baseline.lean) |
| Windows x86-64 PE | [`WindowsBaseline`](../../lean/Expected/QuicConnDrainX86_64Baseline.lean) | [`X86_64.windows_baseline_equal`](../../lean/Proofs/QuicConnDrainX86_64Baseline.lean) |
| Linux RISC-V RV64GC ELF | [`LinuxBaseline`](../../lean/Expected/QuicConnDrainRISCV64Baseline.lean) | [`RISCV64.linux_baseline_equal`](../../lean/Proofs/QuicConnDrainRISCV64Baseline.lean) |

The independently sealed Expected source closures were compiled before the
proof providers. The providers replayed against those OLeans and the pinned
ISA models with Lean 4.29.1 at trust level 0. Each registered declaration
depends on `propext`, `Classical.choice`, and `Quot.sound`. Validation ran
on the development server under the assumed independent-review condition.

| Expected closure | Commit | Source archive SHA-256 |
| --- | --- | --- |
| ARM64 | `9c81bf6` | `fd52df0539d91744bd879cfb03b25141612f76b4863c6a610127d9e722c1c725` |
| x86-64 | `538b3f8` | `267f86e9a228063620fe8736d6170a21c665b66e10564123d4cb4db59db7331c` |
| RISC-V | `845d0d2` | `ac4b25f5f815056b9ae46fdd047235ed7ac9b4691c83934de7ca537bcf62b679` |

## Linked runners

The [linked statement](../../lean/Expected/QuicConnDrainLinked.lean)
records the drain and timer entry addresses, the timer's PTO call and
callee, and the three incoming calls and their continuations. The addresses
use a common load slide. The linked checks authenticated the fetched drain
bytes and all targets and continuations. The timer and PTO bytes were
identical to the checked close-timer build.

The runner source commit is `5adc5a31`. The runner manifest SHA-256 is
`0aa4c9b8b3c2841f78838fde2ae46204dbd015a468d9c5235991d9da979f5517`.
The linked receipt SHA-256 is
`e0eefde57035d3939c484df8895a484e4f7528e656c776250b8e45937d0107fc`.
The Linux x86-64, ARM64 and RISC-V runners and the native macOS ARM64
runner each passed application and focused transition tests. The focused
tests ran 20,560 cases per runner, checking the exact memory writes and
deadline, error and idempotence behavior.

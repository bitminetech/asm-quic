# quic_idle_reset verification

## Current linked proof

The [timer checker](../../tests/verification/check_timer_calls.py) extracts
each registered image and its call sites from the expected Lean module.
The nested PTO call must match the checked callee on the same runner,
including its target, instruction bytes and continuation. The baseline
constructs a bounded execution and proves that repeating the fetched
steps for that instruction count yields the same trace, reference memory
and ABI result.

The [linked placements](../../lean/Expected/QuicIdleResetLinked.lean)
cover all four incoming calls. RV64 observations carry the fetch and
decode equations for the instruction that produced the memory event.
The vector check evaluates all 65,543 cases against the local reference.

The core ABI takes pointers to a 2520-byte connection, an aligned 8-byte clock
word in microseconds, and an aligned 8-byte keep-alive word in milliseconds.
The routine returns status zero. It writes the idle and ping deadlines at
connection offsets `0x908` and `0x928`.

The [independent reference](../../lean/Reference/QuicIdleReset.lean) selects
the smaller nonzero timeout and enforces the three-PTO minimum from RFC 9000
§10.1. It uses the Application Data recovery reference from RFC 9002 §6.2.1.
A disabled timer uses `2^64 - 1`. An enabled deadline saturates at
`2^64 - 2`, including when the PTO cannot be represented. The
[arithmetic proof](../../lean/Proofs/QuicIdleResetArithmetic.lean) covers the
full 64-bit input domain. The sealed reference source archive is
`trusted/idle-reset-reference-cc35338/source.tar`, SHA-256
`610f68b75cacbe95691f9a876cd267b3ac1576295042a0e0851c931f8f8a6272`.

## ARM64 development baseline

The [registered statements](../../lean/Expected/QuicIdleResetARM64Baseline.lean)
and [providers](../../lean/Proofs/QuicIdleResetARM64Baseline.lean) cover Linux,
macOS and Windows ARM64. Each proof starts with the first fetched instruction,
follows the disabled or enabled idle path, composes the checked uncapped PTO
execution at the actual linked address when needed, and returns to the caller.
It proves the reference memory and returned status, restored SP, FP, LR and
callee-saved GPRs, modeled ambient state, bounded reads and writes, and
public-input-dependent control flow and access addresses. The complete trace
uses at most 110 retired instructions, including the optional PTO execution.

The entry premises provide executable images for both functions, the selected
incoming call and continuation bytes, and placement under a common
page-aligned slide. Linux ELF uses fixed placement. Writable stack space,
connection and argument words are independently mapped in ordinary memory.
The private 64-byte scratch frame is disjoint from both code images, the
connection, and the clock and keep-alive buffers. The connection is disjoint
from both code images and from both input buffers. The public view includes
the function, return, buffer and stack addresses and timer and recovery
operands. It excludes prior deadlines and stack contents.

The independently supplied candidate-free closure is
`trusted/idle-reset-arm64-baseline-c8e006f/source.tar`, SHA-256
`0a391e36d0a84138a33ebb0c88e497545045a955ac6103ea0a4a5795df03d084`.
Fresh source replay used Lean 4.29.1 at trust level zero, the trusted ARM64
model from `put24-arm64-f237434`, and the inherited PTO arithmetic statement
blob `499f6a022892120ed6e5d1327a9f4550dac9d8b9` from the base tree.
`CheckScoped` compared each theorem with its exact sealed statement, and
`leanchecker --fresh` replayed the proof module. The theorem roots depend on
`propext`, `Quot.sound` and `Classical.choice`.

## x86-64 development baseline

The [registered statements](../../lean/Expected/QuicIdleResetX86_64Baseline.lean)
and [providers](../../lean/Proofs/QuicIdleResetX86_64Baseline.lean) cover Linux,
macOS and Windows x86-64. The checked trace composes the fetched caller
instructions with the uncapped PTO proof at the actual linked target.
The proof establishes exact reference memory, status zero, return to the
saved caller PC, restored stack and callee-saved registers, bounded accesses,
and a trace determined by public inputs. The 110-instruction bound includes
the optional PTO call.

The independently supplied candidate-free closure is
`trusted/idle-reset-x86-baseline-edd3f5b/source.tar`, SHA-256
`d213da562bb617b6fc149051c802c39f97ad16814745188966e2ef7768b1b822`.
Fresh source replay used Lean 4.29.1 at trust level zero and the trusted x86
model from `put24-x86-3a1ce9d`. All three exact theorem checks and
`leanchecker --fresh` passed. The theorem roots depend on `propext`,
`Quot.sound` and `Classical.choice`. Replay evidence is in
`quic-idle-reset-agent/x86-idle-fresh.2UqgTT/check`.

## Linux RV64 development baseline

The [registered statement](../../lean/Expected/QuicIdleResetRISCV64Baseline.lean)
and [provider](../../lean/Proofs/QuicIdleResetRISCV64Baseline.lean) cover the
exact linked Linux RV64 image. The proof follows the real Sail fetch and
retire operations from the entry to the caller's continuation. On the enabled
idle path it executes the checked uncapped PTO leaf. The leaf has a separate
protection footprint for the packet-space word written by the caller, and the
leaf's output remains writable. The idle reset restores `ra` and `sp`, returns
status zero, and establishes the reference memory and control-register frame.
The 110-instruction bound includes the nested leaf. The public view contains the
addresses and the timer and recovery values that determine the executed trace.

The independently supplied candidate-free closure is
`trusted/idle-reset-rv-baseline-b06c021/source.tar`, SHA-256
`c7455b2cd466d4d409fb478be4a428d5982416f8d659122d807045d6ea684e78`.
The [Lean-emitted nested fetch image](../../tests/verification/QuicIdleResetRISCV64PTOImage.lean)
matches all 102 bytes at `0x56540` in the linked ELF, including the two padding
bytes `13 00`. Its SHA-256 is
`1c94a60bbe358a5a8b34a5078e5e3019f88b0ceaa7ee9765a9e2d94859fe313c`.

The replay used Lean 4.29.1 at trust level zero and the pinned Sail model
from `put24-riscv64-4d891dd`. `CheckScoped` matched the exact sealed
statement and found only `propext`, `Quot.sound` and `Classical.choice`.
The `leanchecker --fresh` replay passed. The evidence directory is
`quic-idle-reset-agent/rv-idle-fresh.cjdBIT/check`.

| Evidence | SHA-256 |
| --- | --- |
| `linux.log` | `7fbec6c4bac55a4df68bf98fbc32b12b509b04c273d119b2c7058cb440da6968` |
| `fresh.log` | `c2754bc79a05a10aed45266ff9eb70fbb3b52f7f9745c12f0e2d0ce62d81e04a` |
| `linked-pto.log` | `c05b75aedaa7125e1eac3f8c4204e94ca19563a781930ca8ed2c57319c754cc1` |

## Historical development runners

The runner source commit was `36f9ad3c834b1f6ca45c659c62b98a2126137dbe`.
The runner manifest SHA-256 is
`10f2b81a93a45e5dbff4f13a0f6ab459a7b57f2c7e056b80a5c4c29a38cc1f53`.
The [link audit](../../tests/verification/check_idle_reset_linked.py) uses
[Lean-emitted registration data](../../tests/verification/QuicIdleResetLinkedRegistration.lean),
disassembles each executable, checks the four incoming call sites and their
continuation bytes, and compares the actual nested PTO call, continuation,
leaf image and RISC-V fetch padding. It also checks executable mapping and
relocation exclusion for the protected bytes.

| Profile | Entry | PTO call | Continuation | PTO entry | Fetched baseline |
| --- | --- | --- | --- | --- | --- |
| Linux ARM64 | `0x251f00` | `0x251f68` | `0x251f6c` | `0x251be0` | Checked |
| macOS ARM64 | `0x1000129b0` | `0x100012a18` | `0x100012a1c` | `0x100012690` | Checked |
| Windows ARM64 | `0x14001bc60` | `0x14001bcc8` | `0x14001bccc` | `0x14001b940` | Checked |
| Linux x86-64 | `0x241cd0` | `0x241d3f` | `0x241d44` | `0x2419d0` | Checked |
| macOS x86-64 | `0x1000131d0` | `0x10001323f` | `0x100013244` | `0x100012ed0` | Checked |
| Windows x86-64 | `0x14001d6a0` | `0x14001d70f` | `0x14001d714` | `0x14001d3a0` | Checked |
| Linux RV64 | `0x56810` | `0x56884` | `0x56888` | `0x56540` | Checked |

The audited immediate callers are `quic_accept`, `quic_packet_in`,
`quic_packet_finish`, and `quic_on_dial`. The linked runners exercised the
[focused C fixture](../../tests/runner/idle_reset_linux.c) on Linux x86-64,
Linux ARM64, Linux RV64 and macOS ARM64. All 65,543 cases passed, including
the advertised-timeout selection, disabled timers, PTO backoff, overflow,
and sentinel boundaries. The independent
[Lean reference vectors](../../tests/verification/QuicIdleResetVectors.lean)
matched the same case set.

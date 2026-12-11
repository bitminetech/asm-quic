# quic_set_loss_timer verification

The [function requirements](../reference/recovery.md#function-quic_set_loss_timer)
specify explicit connection and clock buffer arguments. The timer reads the
packet-space loss times first, applies the repository's probe policy when
needed, and stores the selected deadline in the connection. The
[Lean reference](../../lean/Reference/QuicSetLossTimer.lean) follows RFC 9002
section 6.2 and Appendix A.8 under that policy. It uses the checked repository
PTO reference for unbounded duration arithmetic. The
[arithmetic proof](../../lean/Proofs/QuicSetLossTimerArithmetic.lean) connects
the PTO leaf's overflow sentinel and the assembly's checked word addition
with saturation in the reference.

## Linked development runners

The initial development source commit is
`1ecb6973c863197fb937b420b7ba2d233106cc46`. The independently built seven-target
runner manifest has SHA-256
`c65cd9701927803794ef64e861f5cb1dcfa8be11c2116236a1224c592eaea5d0`.
The [linked checker](../../tests/verification/check_set_loss_timer_linked.py)
checks manifest and artifact hashes, function bytes, executable placement,
relocations, six incoming calls and their continuations, and two call sites
each to `quic_space` and `quic_pto_period`. It uses the existing leaf checkers
to check the callees' linked images. The checker generates independent Lean
comparisons to the [recorded placements](../../lean/Expected/QuicSetLossTimerLinked.lean).
The [call encoding proof](../../lean/Proofs/QuicSetLossTimerLinked.lean)
checks direct destinations and continuation positions under a common slide.
The static boundary trusts the pinned LLVM decoder and object-format parsing.
At runtime the loader and caller must establish the recorded executable
mapping and return address.

The linked receipt `quic_set_loss_timer/linked.json` has SHA-256
`888c0f7a0ec78cf5fcca322ef964d840a13c2439fb6056170488acc98dfb82a2`.
The generated comparison `quic_set_loss_timer/MeasuredBinding.lean` has
SHA-256 `154d1f33bb7c6dec34da247a6790f19ff9ee2dad7eaf30b18ae4e4ce7fb4a30b`.

The final development source commit is `b1163d0`. Its seven-target manifest
has SHA-256 `679fc48b795537be1dad601ea6686f88a447edfd84f14b683cf53c77b9b39504`.
The independent linked placement receipt has SHA-256
`dc8f6ab0b8b1e3dc7ddf5f696d6656346f8d52361482fdb80dfa38482767654d`.
The final timer models incorporate the measured displacement changes
and use the same callee bodies. The [final call encoding proof](../../lean/Proofs/QuicSetLossTimerRelinked.lean)
checks the six incoming and four nested calls and their continuation
addresses on all seven profiles.

## Fetched ARM64 execution

The ARM64 [execution theorem](../../lean/Proofs/QuicSetLossTimerARM64Execution.lean)
composes the fetched timer with the linked `quic_space` and
`quic_pto_period` leaves through the caller return. It checks both
three-space scans, the closing and handshake gates, overflow saturation,
the optional anti-deadlock probe, and the deadline store. The timer writes
the reference deadline, returns status zero, restores its six saved
registers and the stack pointer, and retires at most 346 instructions
including the callees. The fetch relation records each retired instruction
address and each observed memory access address and width. The
[ordered commit statement](../../lean/Expected/QuicSetLossTimerARM64CommitOrder.lean)
fixes the terminal six events, beginning with the timer write and ending
with the caller return.

The [byte-frame theorem](../../lean/Proofs/QuicSetLossTimerARM64Bytes.lean)
checks the stored timer's readback, all bytes outside the timer's own
frame and deadline word, and the eight bytes of the leased clock word.

## Fetched x86-64 and RV64GC execution

The Linux x86-64 [execution theorem](../../lean/Proofs/QuicSetLossTimerX86_64Execution.lean)
composes all caller paths with both fetched callee models. It checks the
reference deadline and status, the saved registers and stack pointer, and
the byte frame. The [observation theorem](../../lean/Proofs/QuicSetLossTimerX86_64Observation.lean)
bounds the run by 351 retired instructions, accounts for the widths of
observed data accesses, and orders the deadline write before the stack
and register restores and return.

The Linux RV64GC [execution theorem](../../lean/Proofs/QuicSetLossTimerRISCV64Execution.lean)
connects fetched entry and return to both three-iteration scans and both
registered callees. The [trace theorem](../../lean/Proofs/QuicSetLossTimerRISCV64Trace.lean)
records the retired PCs and data accesses in order, including callee
observations, with a bound of 360 instructions. The
[physical byte-frame theorem](../../lean/Proofs/QuicSetLossTimerRISCV64Bytes.lean)
checks the little-endian output bytes and preserves bytes outside the stack
and output leases. The [ABI theorem](../../lean/Proofs/QuicSetLossTimerRISCV64ABI.lean)
derives restoration of the saved registers from their entry values and
the physical stack layout, using word separation and the platform's
physical-to-mapped byte readback.

The x86-64 [image proof](../../lean/Proofs/QuicSetLossTimerX86_64Image.lean)
checks that the pinned instruction decoder covers each recorded
instruction boundary with the measured byte length. The RV64GC
[image proof](../../lean/Proofs/QuicSetLossTimerRISCV64Image.lean)
checks each instruction's compressed or base width against the linked
boundaries.

The fetched theorems use the final development images. The three x86-64
profiles share one instruction image and relative callee placement, as
do the three ARM64 profiles. Section 8 registration is pending for the
complete ABI, lease and observation obligations.

## Runtime checks

The exact runners and shell loops passed on Linux x86-64 natively and
Linux ARM64 and RV64GC under QEMU. The runner and shell loop also passed
on macOS ARM64. The focused [Linux differential cases](../../tests/runner/set_loss_timer_linux.c)
passed on all three Linux ISAs. They compare the stored value with a
128-bit arithmetic reference and check the return code, both buffers,
and guard words across 4,096 cases.

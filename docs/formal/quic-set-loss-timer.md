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

The development source commit is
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

## Fetched ARM64 segments

The [expected ARM64 segments](../../lean/Expected/QuicSetLossTimerARM64.lean)
use the pinned ARM64 model to fetch bytes through actual program counters,
including the timer's BL target and the space leaf's return. Checked
segments cover the timer prologue, the first complete `quic_space` call
and return, the repeated space lookup sequence in both scans, and the
loss-minimum update with its next-iteration decision. The checked
PTO segments compose the fetched leaf at both linked BL targets. The
checked epilogue records the final connection word store, status, saved
register and stack restoration, and return. These segments
record instruction addresses and the observed width and address of each
memory access.

The Section 8 `equal` registration is pending. It requires the complete
timer paths, the full ABI and byte-frame result, and the independent
statement and kernel gate for all seven target profiles.

## x86-64 and RV64GC instruction images

The x86-64 [image proof](../../lean/Proofs/QuicSetLossTimerX86_64Image.lean)
checks that the pinned instruction decoder covers each recorded instruction
boundary with the measured byte length. The RV64GC
[image proof](../../lean/Proofs/QuicSetLossTimerRISCV64Image.lean) checks
each instruction's compressed or base width against the linked boundaries.
Both ISA models define fetched traces with addresses and memory-access widths.

## Runtime checks

The exact runners and shell loops passed on Linux x86-64 natively and
Linux ARM64 and RV64GC under QEMU. The runner and shell loop also passed
on macOS ARM64. The focused [Linux differential cases](../../tests/runner/set_loss_timer_linux.c)
passed on all three Linux ISAs. They compare the stored value with a
128-bit arithmetic reference and check the return code, both buffers,
and guard words across 4,096 cases.

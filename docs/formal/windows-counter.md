# Windows performance counter

The Windows 10 shell calls
[QueryPerformanceCounter](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/profileapi/nf-profileapi-queryperformancecounter.md)
and [QueryPerformanceFrequency](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/profileapi/nf-profileapi-queryperformancefrequency.md).
The pinned Windows contract guarantees success for valid pointers. The
frequency is fixed at boot. The counter provides an interval clock with
no Unix epoch interpretation.

The local profile assumes a nonnegative signed 64-bit counter and a positive
frequency no greater than 18,446,744,073,709 ticks per second. The scaled
time must fit a u64. These are arithmetic preconditions of the adapter.
The frequency bound makes the product of the fractional remainder and
one million fit a single 64-bit ARM register. The x86-64 code divides
the full 128-bit product.

Both calls are synchronous. The loader resolves the two import slots to
the named Windows APIs and keeps them stable. The caller provides ordinary
RAM, exclusive access to the output, committed stack space including
native call headroom, and no asynchronous mutation of the frame.
Each call receives a separate eight-byte output and may change that word,
its native stack area, the x64 home area and volatile registers. It must
preserve the rest of the caller frame and native nonvolatile state.
The provider may observe the time. Its waiting time and internal work
are outside the modeled instruction budget.

## Proof and binding

The [reference](../../lean/Reference/QuicShellNow.lean) computes the
integer quotient using unbounded natural numbers. The
[interaction model](../../lean/Expected/QuicShellNowModel.lean) splits
execution at the resolved counter and frequency entry points. The
[composition proof](../../lean/Proofs/QuicShellNow.lean) establishes that
every permitted reply reaches the next boundary and that the instruction
and memory traces are independent of the readings. The bound is 30 local
ARM64 instructions or 15 local x86-64 instructions, plus two native calls.

The Windows [ARM64 proof](../../lean/Proofs/QuicShellNowARM64Equal.lean)
and [x86-64 proof](../../lean/Proofs/QuicShellNowX86Equal.lean) each
export `windows_equal`. The [PE checker](../../tests/verification/check_winsock.py)
compares the Lean image with the linked code, both call sites in the shell,
both outgoing calls and both KERNEL32.dll imports. The trust boundary
includes the pinned disassembler, the PE parser, loader, instruction
models, x86 decode table and image extraction. The
[provider tests](../../tests/runner/winsock_vectors.c) exercise the
linked bytes with controlled readings. The verifier requires absence
of this Windows helper from Linux and macOS binaries.

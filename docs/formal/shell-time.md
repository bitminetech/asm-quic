# Clock, entropy and readiness

The shell consumes native observations outside ETHLIB. The local
[time reference](../../lean/Reference/QuicShellTime.lean) describes
public readings and clock conversions. The [wait](../../lean/Reference/QuicShellWait.lean)
and [tick](../../lean/Reference/QuicShellClock.lean) references determine
which requests to make and what to publish.

## Linux

Use the pinned [clock_gettime](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/kernel/time/posix-timers.c),
[ppoll](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/fs/select.c) and [getrandom](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/drivers/char/random.c) contracts.
CLOCK_MONOTONIC is 1 and CLOCK_REALTIME is 0. A successful timespec
has two little-endian 64-bit fields with nanoseconds below a billion.
The ARM64 [time](https://github.com/google-deepmind/code-verification/blob/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64/Trusted/Syscalls/Kernel/Time.lean)
and [random](https://github.com/google-deepmind/code-verification/blob/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64/Trusted/Syscalls/Drivers/Random.lean)
drivers provide the initialized success cases. The shell also handles
errors, short reads and zero progress. A failed clock produces no usable
timespec. A positive random read supplies exactly the returned byte count
within the requested prefix. Flags are zero. Each retry advances the
destination and reduces the request. A failed or zero-length completion
ends the operation. A successful tick therefore takes at most 32 reads.

The wait uses an eight-byte pollfd per socket with POLLIN set, a
relative timespec, a null signal mask and a kernel signal-set size of
eight. The kernel may modify the stack timeout and revents.

## macOS

[clock_gettime_nsec_np](https://github.com/apple-oss-distributions/Libc/blob/71bbe350ab79eef58113991d817ccc6165061a64/gen/clock_gettime.c)
uses clock IDs 6 and 0. A zero return is treated as an unavailable
reading. The wrapper asks [getentropy](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/man/man2/getentropy.2) for 32 bytes
and tests the low 32 bits of the int result. The [poll](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/man/man2/poll.2)
request has eight-byte entries with POLLIN and a whole millisecond timeout.
The loader establishes and maintains the named libSystem bindings before
entry.

## Windows

[The counter adapter](windows-counter.md) supplies monotonic microseconds.
[GetSystemTimeAsFileTime](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/sysinfoapi/nf-sysinfoapi-getsystemtimeasfiletime.md)
gives 100-nanosecond units since 1601. Subtract 116444736000000000 before
dividing by ten million. [BCryptGenRandom](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/bcrypt/nf-bcrypt-bcryptgenrandom.md)
uses a null provider, 32 bytes and BCRYPT_USE_SYSTEM_PREFERRED_RNG.
Only the low 32 bits of NTSTATUS determine success.
[WSAPoll](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/winsock2/nf-winsock2-wsapoll.md) uses 16-byte entries, full-width
socket identities and POLLRDNORM. Only fd and events are inputs.
[Sleep](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/synchapi/nf-synchapi-sleep.md) receives the same rounded timeout
when the socket list is empty or polling reports SOCKET_ERROR.

## Caller and environment

The caller provides aligned, independently sized buffers with exclusive
access to the output. It keeps the wait inputs stable, owns live sockets
and any required startup references, and prevents concurrent modification
or closure. Calls are synchronous and complete under fair scheduling.
The environment provides committed stack, stable import bindings, the
native ABI, ordinary RAM and no re-entry. No provider retains a pointer.
Time readings must be representable in the Tick units. Wall time starts
at the Unix epoch. The entropy provider supplies cryptographically suitable
bytes. The reference specifies the bytes delivered by that provider and
makes no statistical claim about their distribution.

Times, socket identities, request lengths, provider return codes and
addresses are public. Entropy bytes are private. A failed tick publishes
no data. The caller must discard the entire output and keep it private
even when only a prefix was written. Wait never consumes a datagram.
Its cap bounds the requested delay. Scheduling and a Windows fallback
after polling can affect the elapsed time.

[Time vectors](../../tests/runner/shell-time-vectors.py) execute the
linked routines. The Linux test additionally assembles the same source
with controlled providers to exercise failures, partial progress and
timeout conversion. The other targets use controlled providers reached
through their linked stubs.

## Clock equality

The [clock reference](../../lean/Reference/QuicShellClock.lean) describes
the requests, their replies and the resulting tick. The
[execution proof](../../lean/Proofs/QuicShellClockFlow.lean) follows each
permitted reply to the first return. A positive short Linux read decreases
the remaining byte count. Zero progress terminates the call with an error.
The [target requirements](../../lean/Expected/QuicShellTimeModel.lean)
compare public control flow, memory accesses and requests while leaving
the entropy bytes private.

The [linked checker](../../tests/verification/check_shell_time.py) compares
the caller setup and continuation at all seven incoming calls per build.
It checks the instruction bytes, trap sites and import stubs against the
[loaded image](../../lean/Expected/QuicShellTimeImage.lean). The loader
supplies the recorded targets at a common slide. The Windows proof also
establishes the entry conditions of [quic_shell_now](windows-counter.md)
and applies its proof to the linked adapter. The caller supplies the
adapter stack and stack for its synchronous native calls.

| Targets | Expected statements | Equality theorems |
| --- | --- | --- |
| Linux, macOS and Windows ARM64 | [ARM64](../../lean/Expected/QuicShellClockARM64.lean) | [ARM64](../../lean/Proofs/QuicShellClockARM64Equal.lean) |
| Linux, macOS and Windows x86-64 | [x86-64](../../lean/Expected/QuicShellClockX86.lean) | [x86-64](../../lean/Proofs/QuicShellClockX86Equal.lean) |
| Linux RV64 | [RV64](../../lean/Expected/QuicShellClockRISCV64.lean) | [RV64](../../lean/Proofs/QuicShellClockRISCV64Equal.lean) |

## Wait equality

The [wait reference](../../lean/Reference/QuicShellWait.lean) takes a stable
list of zero to four distinct live sockets and a monotonic deadline. Each
Unix descriptor fits a nonnegative signed int. Windows handles exclude
INVALID_SOCKET. The caller keeps the context and deadline readable and
separate from the frame and supplies stack space for native calls.

The [execution proof](../../lean/Proofs/QuicShellWaitFlow.lean) follows the
monotonic read through the first return. It covers expired deadlines, the
60-second cap, the exact descriptor prefix, and early wakeups. On Windows
an empty list goes straight to Sleep. If WSAPoll reports SOCKET_ERROR in
the low 32 bits, Sleep receives the same rounded timeout. Each request has
its own cap. The caller checks readiness and the deadline again on return.

The [linked checker](../../tests/verification/check_shell_time.py) checks
both incoming calls in every image, including setup and continuation.
It binds the native sites and loader stubs to the
[loaded image](../../lean/Expected/QuicShellTimeImage.lean) and checks
the Windows call to [quic_shell_now](windows-counter.md) against the
verified child entry. The loader keeps these bindings at a common slide.

| Targets | Expected statements | Equality theorems |
| --- | --- | --- |
| Linux, macOS and Windows ARM64 | [ARM64](../../lean/Expected/QuicShellWaitARM64.lean) | [ARM64](../../lean/Proofs/QuicShellWaitARM64Equal.lean) |
| Linux, macOS and Windows x86-64 | [x86-64](../../lean/Expected/QuicShellWaitX86.lean) | [x86-64](../../lean/Proofs/QuicShellWaitX86Equal.lean) |
| Linux RV64 | [RV64](../../lean/Expected/QuicShellWaitRISCV64.lean) | [RV64](../../lean/Proofs/QuicShellWaitRISCV64Equal.lean) |

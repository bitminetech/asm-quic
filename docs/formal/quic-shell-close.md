# UDP shutdown boundary

The [shell requirements](../reference/shell.md#function-quic_shell_close)
and [Lean reference](../../lean/Reference/QuicShellClose.lean) describe
synchronous UDP shutdown. ETHLIB does not define native socket disposal.

## Native operations

* Linux uses the raw [close syscall](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/fs/open.c)
  with one descriptor. The number is 3 on x86-64 and 57 on ARM64 and
  RV64. The caller observes zero or a negative error in the return word.
  The descriptor can have been released even when an error is reported.
* macOS uses libSystem [close](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/man/man2/close.2)
  with one file descriptor. Zero and minus one are the two int results.
* Windows 10 uses [closesocket](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/winsock2/nf-winsock2-closesocket.md)
  with the full SOCKET followed by [WSACleanup](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/winsock2/nf-winsock2-wsacleanup.md)
  without arguments. Each int result is zero or minus one. Upper register
  bits on int returns are unspecified. The report omits thread-local error
  codes, which later operations can overwrite.

## Ownership

The external caller supplies quiescent, distinct UDP sockets and the
startup references assigned to them. The caller serializes access and
keeps other Windows users protected by their own startup references.
No operation can race with final process-wide cleanup. Each cleanup
can consume at most one reference. Even if all previous cleanups succeeded,
each remaining socket still has a reference when its turn starts.

A zero result discharges the corresponding obligation. An error leaves
the caller responsible for determining whether anything is still owned.
Final Windows cleanup can itself release a socket following a failed
close. The caller keeps the old count and records until it has reconciled
ownership using independent platform information or retired the owning
process. A numeric handle may already denote a different resource.
No error authorizes an unconditional retry. A second call on the empty
context does not perform that reconciliation.

## Execution conditions

The loader supplies executable code and stable bindings for the named
imports. On macOS the caller or loader resolves the close slot before
entry and keeps it bound for the full invocation. The environment
provides synchronous completion under fair scheduling, ordinary backed
RAM, disjoint stack and loader storage, and sufficient committed native
stack below the wrapper. Native operations preserve the platform ABI,
use only their permitted stack, loader and OS storage, never re-enter the
shell and retain no pointers into library memory. The platform owns any
later internal processing. Application buffers have no pending accesses.
The public trace includes slot selection, socket identities and results.
Timing excludes native execution and assumes instruction costs depend
only on the public trace.

## Equality and linked code

The [interaction reference](../../lean/Reference/QuicShellClose.lean)
specifies requests, completion words and handoff records. ETHLIB does
not specify native descriptor ownership. The Linux UDP descriptor
table is outside the file model, so the boundary uses the platform
contract above. The proof includes the trap instruction and its arguments.
For macOS and Windows it includes the call, import stub, slot read,
return address and resumption through the native ABI. The loader must
have resolved the named slot before entry.

The [loop proof](../../lean/Proofs/QuicShellCloseLoop.lean) considers
each allowed reply and carries the preceding reports through the first
return. The [linked checker](../../tests/verification/check_shell_close.py)
checks the caller setup, branch, continuation, instruction boundaries
and every imported symbol against the shell executable.

| Targets | Expected statements | Equality proofs |
| --- | --- | --- |
| Linux, macOS and Windows ARM64 | [ARM64](../../lean/Expected/QuicShellCloseARM64.lean) | [ARM64](../../lean/Proofs/QuicShellCloseARM64Equal.lean) |
| Linux, macOS and Windows x86-64 | [x86-64](../../lean/Expected/QuicShellCloseX86.lean) | [x86-64](../../lean/Proofs/QuicShellCloseX86Equal.lean) |
| Linux RV64 | [RV64](../../lean/Expected/QuicShellCloseRISCV64.lean) | [RV64](../../lean/Proofs/QuicShellCloseRISCV64Equal.lean) |

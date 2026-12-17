# macOS descriptor flags

The macOS 11 profile uses Apple's pinned
[fcntl specification](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/man/man2/fcntl.2),
[header](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/sys/fcntl.h)
and [kernel implementation](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/kern/kern_descrip.c).
The [reference](../../lean/Reference/QuicShellFcntl.lean) tracks the
caller's ownership and knowledge of nonblocking and close-on-exec flags.
The signed int return is zero or minus one. A failed flag change need
not restore the old flag. The caller retains the socket, treats the
requested setting as unknown and takes the close path on error.

The caller serializes access to the descriptor and lends the wrapper
ordinary mapped RAM and committed native stack space. The operation
is synchronous and has no callbacks, retained buffers or pending work.
libSystem and dyld may use their internal state, thread error state and
the provided native stack. The loader owns the import pointer and may
resolve it on first use. The entry reached through the Mach-O stub
must implement the named libSystem operation, including any lazy binding.
Native code preserves its nonvolatile registers, caller frame and
permissions. Native latency, process faults and asynchronous mutation
are outside this profile.

The [linked tests](../../tests/runner/fcntl-vectors.py) copy the actual
function and stub bytes with their relative addresses and page offsets
intact. A provider checks the variadic argument and returns dirty high
bits. Cases cover both commands, both outcomes and descriptors 0, 7
and 2147483647.

## Proof boundary

The [ARM64](../../lean/Proofs/QuicShellFcntlARM64Equal.lean) and
[x86-64](../../lean/Proofs/QuicShellFcntlX86Equal.lean) proofs each
export `macos_equal`. They cover 19 and 14 local instructions respectively,
including the stub, plus one native transition. The
[interaction proof](../../lean/Proofs/QuicShellFcntl.lean) covers all
conforming native returns and stops at the first return to the caller.

The [binding checker](../../tests/verification/check_fcntl.py) checks
the input sites, the exact call and return offsets, the Mach-O stub,
the indirect symbol indices and the libSystem lazy binding. Trusted
components include the pinned disassembler, the binary parsers, x86
decode table, ISA semantics, image extraction and comparison code.
The loader and provider contract remains an environment assumption.

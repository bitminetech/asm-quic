# UDP socket acquisition

The [bind requirements](../reference/shell.md#function-quic_shell_bind)
cover one synchronous attempt. The caller provides an exclusively owned
context with up to four distinct live sockets and legal platform handles.
Socket count, address family, address and port, native results and resource
IDs are public. No decision depends on the other contexts' contents or
the previous output bytes. The caller protects all private storage and
controls invocation timing and use of the published results.

## Provider boundary

The trusted environment supplies stable imports, ordinary memory, native
stack and normal synchronous completion without reentrancy. A successful
socket call supplies a fresh owned handle. The provider borrows option and
address data only during a call. The [address conversion](quic-shell-sockaddr.md)
uses ETHLIB port byte order. The shell passes the first 16 bytes for IPv4 or
28 for IPv6. A successful name lookup supplies a complete native address of
the socket family within 32 bytes. The [decoder](quic-shell-address.md)
provides both copies of the published local address.

* Linux uses the pinned [kernel socket implementation](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/net/socket.c)
  for `socket`, `setsockopt`, `bind` and `getsockname`. The socket type
  includes nonblocking and close-on-exec flags. The raw error range
  includes both −4095 and −1.
* macOS uses the pinned libSystem interfaces for
  [socket](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/man/man2/socket.2),
  [setsockopt](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/man/man2/setsockopt.2),
  [bind](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/man/man2/bind.2) and
  [getsockname](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/man/man2/getsockname.2).
  Both `fcntl` operations to set nonblocking mode and close-on-exec must succeed.
* Windows uses the [Winsock startup and reset helpers](windows-winsock.md) with
  [socket](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/winsock2/nf-winsock2-socket.md),
  [ioctlsocket](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/winsock2/nf-winsock2-ioctlsocket.md),
  [setsockopt](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/winsock2/nf-winsock2-setsockopt.md),
  [bind](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/winsock2/nf-winsock2-bind.md) and
  [getsockname](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/winsock2/nf-winsock2-getsockname.md).
  The socket is a full-width SOCKET. Only the low 32 bits of an int
  return are meaningful. The caller ensures the provider supports Winsock 2.2.

## Acquisition and release

The capacity check precedes all native operations. Once an attempt starts,
the caller must accept its result even if an operation fails. Each acquired
socket is either appended to the context or submitted for close exactly
once. A successful startup on Windows contributes one reference to the new
entry or incurs one cleanup call after any necessary socket close.

The [shutdown contract](quic-shell-close.md) governs close and cleanup
outcomes. The caller retains responsibility for uncertain releases until
it can establish ownership independently or retire the process. It must
never blindly close the reported number again. A final Windows cleanup can
itself release resources. No pending access to a borrowed buffer survives.

## Vectors

Run [the driver](../../tests/runner/shell-time-vectors.py) with `--bind`,
the target, the linked loop, the LLVM directory and any emulator arguments.
The [vectors](../../tests/runner/shell_bind_vectors.c) check both families
and counts zero through four. Controlled providers check argument values,
call order, optional and mandatory failures and all combinations of close
and cleanup results. Linux also runs the linked body with real loopback
sockets and a port collision.

## Equality through return

The [control flow proof](../../lean/Proofs/QuicShellBindFlow.lean) covers the
capacity check and every sequence of permitted provider completions. The
[helper contracts](../../lean/Expected/QuicShellBindAdapters.lean) require
a complete execution of each nested helper. The caller establishes the
helper's entry conditions and uses its verified return guarantees. The
linked-image check matches each site and continuation to a checked callee
in the same executable.

| Targets | Expected statements | Equality proofs |
|---|---|---|
| Linux, macOS and Windows ARM64 | [ARM64](../../lean/Expected/QuicShellBindARM64.lean) | [Linux, macOS and Windows](../../lean/Proofs/QuicShellBindARM64Equal.lean) |
| Linux, macOS and Windows x86-64 | [x86-64](../../lean/Expected/QuicShellBindX86.lean) | [Linux, macOS and Windows](../../lean/Proofs/QuicShellBindX86Equal.lean) |
| Linux RV64 | [RV64](../../lean/Expected/QuicShellBindRISCV64.lean) | [Linux](../../lean/Proofs/QuicShellBindRISCV64Linux.lean) |

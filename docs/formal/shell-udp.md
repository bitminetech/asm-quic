# UDP shell interactions

The [send reference](../../lean/Reference/QuicShellSend.lean) projects the
[step actions](../reference/node.md#type-action) onto the fields the shell
uses. A SEND with a live socket ID requests one datagram. The
[address converter](quic-shell-sockaddr.md) uses ETHLIB byte order for the
port. The OS sees only the first 16 or 28 bytes of the native address,
including initialized padding, and the declared payload. Every request
completes synchronously. An error drops that datagram without changing
the remaining requests. Success permits local acceptance and gives no
delivery guarantee. A zero-length datagram is a valid request.

## Native providers

The caller owns the context, lends the sockets exclusively and keeps the
send list immutable. The caller grants exclusive access to the receive list. The provider can read the send buffers only during
the call. It retains no borrow on completion. The environment supplies
nonblocking UDP sockets, enough native stack, stable import bindings,
completion of each call and no reentrant access to these resources.

- Linux uses [sendto](https://git.kernel.org/pub/scm/docs/man-pages/man-pages.git/tree/man/man2/send.2?id=efc71944cf19b4b6accc4bb7d0228e0a8c551afa) and
  [recvfrom](https://git.kernel.org/pub/scm/docs/man-pages/man-pages.git/tree/man/man2/recv.2?id=efc71944cf19b4b6accc4bb7d0228e0a8c551afa)
  through [the kernel socket boundary](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/net/socket.c).
  MSG_DONTWAIT is 0x40. Negative error returns include both −4095 and −1.
- macOS uses libSystem [sendto](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/man/man2/sendto.2)
  and [recvfrom](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/man/man2/recvfrom.2).
  MSG_DONTWAIT is 0x80.
- Windows uses Winsock [sendto](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/winsock2/nf-winsock2-sendto.md)
  and [recvfrom](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/winsock2/nf-winsock2-recvfrom.md).
  The flags are zero. Socket handles retain all 64 bits. Lengths are
  signed 32-bit arguments. Only the low 32 bits of the return value
  identify SOCKET_ERROR.

## Checks

The [linked image](../../lean/Expected/QuicShellUDPImage.lean) records each
caller window, instruction boundary, native call, import stub and slot.
The [checker](../../tests/verification/check_shell_time.py) also matches the
address helper to its own recorded caller and continuation in that binary.
The [vectors](../../tests/runner/shell_udp_vectors.c) exercise IPv4 and IPv6,
mixed actions, unknown sockets, provider errors, nonstandard part offsets
and the exact capacity boundary. Run the [vector driver](../../tests/runner/shell-time-vectors.py)
with `--udp` followed by the target, linked loop, LLVM directory and any
emulator arguments. Linux additionally uses a separate assembly build for
controlled replies at each syscall.

## Send equality

The [send loop](../../lean/Proofs/QuicShellSendFlow.lean) follows the
action cursor to the end of the list. For every matching SEND it calls
the checked address converter before sending and advances after every
permitted provider return. The expected statements quantify over the
load placement, the admitted entry states and the action list. They
cover the full execution through the first return, including the stack
frame, preserved registers and the order of the requests.

| Targets | Expected statements | Equality theorems |
| --- | --- | --- |
| Linux, macOS and Windows ARM64 | [ARM64](../../lean/Expected/QuicShellSendARM64.lean) | [ARM64](../../lean/Proofs/QuicShellSendARM64Equal.lean) |
| Linux, macOS and Windows x86-64 | [x86-64](../../lean/Expected/QuicShellSendX86.lean) | [x86-64](../../lean/Proofs/QuicShellSendX86Equal.lean) |
| Linux RV64 | [RV64](../../lean/Expected/QuicShellSendRISCV64.lean) | [RV64](../../lean/Proofs/QuicShellSendRISCV64Equal.lean) |

## Receive equality

The [receive reference](../../lean/Reference/QuicShellReceive.lean) reads the
next provider reply by attempt number. Each attempt requires 2112 free bytes.
An error advances to the next socket without publishing an event. Success
appends a 64-byte header and the returned payload, rounds the record size up
to a multiple of eight and retries the same socket. Even a stream of empty
datagrams exhausts the available space.

The [loop proof](../../lean/Proofs/QuicShellReceiveFlow.lean) covers every
admitted entry and provider reply through the first return. The provider
supplies a native IPv4 or IPv6 source and at most 2048 bytes on success.
The [address helper](quic-shell-address.md) decodes the peer using ETHLIB
byte order. The [publication proof](../../lean/Proofs/QuicShellReceiveHeader.lean)
preserves previous events and verifies the occupied length, socket index,
peer and payload. The event list's unused capacity and alignment padding
remain private. The observable control path can depend on the socket,
success or error, family and payload length.

| Targets | Expected statements | Equality theorems |
| --- | --- | --- |
| Linux, macOS and Windows ARM64 | [ARM64](../../lean/Expected/QuicShellReceiveARM64.lean) | [ARM64](../../lean/Proofs/QuicShellReceiveARM64Equal.lean) |
| Linux, macOS and Windows x86-64 | [x86-64](../../lean/Expected/QuicShellReceiveX86.lean) | [x86-64](../../lean/Proofs/QuicShellReceiveX86Equal.lean) |
| Linux RV64 | [RV64](../../lean/Expected/QuicShellReceiveRISCV64.lean) | [RV64](../../lean/Proofs/QuicShellReceiveRISCV64Equal.lean) |

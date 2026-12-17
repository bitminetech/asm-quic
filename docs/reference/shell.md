# Shell

UDP sockets, clock and random bytes.

## Contents

### Functions

- [`quic_shell_init`](#function-quic_shell_init): builds a shell context with no socket.
- [`quic_shell_bind`](#function-quic_shell_bind): opens a UDP socket.
- [`quic_shell_send`](#function-quic_shell_send): sends the SEND actions of a step.
- [`quic_shell_receive`](#function-quic_shell_receive): reads waiting datagrams.
- [`quic_shell_wait`](#function-quic_shell_wait): waits for a datagram or a time.
- [`quic_shell_clock`](#function-quic_shell_clock): reads the time and random bytes.
- [`quic_shell_close`](#function-quic_shell_close): retires sockets and records native results.
- [`quic_shell_sockaddr`](#function-quic_shell_sockaddr): builds a native socket address.
- [`quic_shell_address`](#function-quic_shell_address): reads a native socket address.
- [`quic_shell_fcntl`](#function-quic_shell_fcntl): calls fcntl.
- [`quic_shell_wsa_start`](#function-quic_shell_wsa_start): starts Winsock 2.2.
- [`quic_shell_no_connreset`](#function-quic_shell_no_connreset): turns off WSAECONNRESET on a UDP socket.
- [`quic_shell_now`](#function-quic_shell_now): reads the monotonic time.

### Types

- [`ShellContext`](#type-shellcontext): the UDP sockets of the shell.
- [`BindResult`](#type-bindresult): the output of `quic_shell_bind`.

### Constants

- `QUIC_OS_ERROR`: status 9: an OS call of the shell failed.
- `QUIC_SHELL_SIZE`: bytes of a ShellContext: 176.
- `QUIC_SH_MAX`: sockets a context holds: 4.
- `QUIC_RECEIVE_MAX`: the largest datagram the shell reads: 2048 bytes.

## Spec

- Document: [ARCHITECTURE.md](https://github.com/bitminetech/asm-standard/blob/2a19d3f7fa737af1c01720b6e891703e53a682aa/ARCHITECTURE.md) sections 2 and 6, asm-standard at commit 2a19d3f.
- Section: the shell of this library: UDP sockets, the clock and random bytes, for Linux (system calls), macOS (libSystem) and Windows (Winsock 2, kernel32, bcrypt).

## OS calls

| OS | Calls | Requirements |
|---|---|---|
| Linux | System calls `socket`, `setsockopt`, `bind`, `getsockname`, `sendto`, `recvfrom`, `ppoll`, `close`, `clock_gettime`, `getrandom` | Linux 3.17 or later, for `getrandom`. Numbers and layouts from the kernel uapi headers of each ISA, as in Debian trixie |
| macOS | libSystem functions of the `# uses` lines in [platform/deps.sh](../../platform/deps.sh) | macOS 11.0 or later |
| Windows | The ws2_32, kernel32 and bcrypt functions of the `# uses` lines in [platform/deps.sh](../../platform/deps.sh) | Windows 10 or later |

- The OS calls use their own native stack, beyond the stack limit of the library's functions.

## Function `quic_shell_init`

Builds a shell context with no socket.

### Signature

```
quic_shell_init(ctx) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | resource context | [`ShellContext`](#type-shellcontext) |

### Returns

- `QUIC_OK`: The context is ready.
- `QUIC_BUFFER_TOO_SMALL`: The size field of the context is below `QUIC_SHELL_SIZE`.

### Caller must

- Supply a live, exclusively owned, 8-byte aligned region of at least eight bytes. Establish the extent independently and write its actual size to the first word.
- Supply writable count storage at offset 8 when the context fits. Keep it separate from code and stack.
- Ensure the context owns no live descriptors and has no pending operations. Treat the extent, placement and invocation timing as public and protect any inactive storage when using the result.

### Function does

- Checks the size against the 176 bytes required for the header, count and four socket records.
- Clears the count on success and leaves every context byte unchanged on failure.
- Reveals whether the context fits through the status and execution path.

### Function never

- Reads the old count or inactive slots, changes the header or writes a socket record.
- Opens or closes sockets, calls the OS, retains a pointer or starts pending work.

### Proof

[`equal` covers the seven shell targets](../formal/quic-shell-init.md).
The expected statements are registered for [ARM64](../../lean/Expected/QuicShellInitARM64Baseline.lean),
[x86-64](../../lean/Expected/QuicShellInitX86_64Baseline.lean) and [RV64](../../lean/Expected/QuicShellInitRISCV64Baseline.lean).

### Limits

- Stack of its own: 8 bytes on Linux x86-64, 96 bytes on Linux ARM64, 112 bytes on Linux RISC-V, 8 bytes on macOS x86-64, 96 bytes on macOS ARM64, 8 bytes on Windows x86-64, 96 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L2.
- Symbol: `quic_shell_init` (`_quic_shell_init` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `ctx`.

## Function `quic_shell_bind`

Opens a non-blocking UDP socket bound to an address.

### Signature

```
quic_shell_bind(ctx, addr, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | resource context | [`ShellContext`](#type-shellcontext) |
| `addr` | input | [`Address`](node.md#type-address): port 0 picks a free port |
| `result` | output | [`BindResult`](#type-bindresult) |

### Returns

- `QUIC_BUFFER_TOO_SMALL` if the context already holds four sockets. No native call occurs.
- `QUIC_OK` for every completed attempt. Check `result.socket` before using the address. A value of `QUIC_NONE` reports an OS failure and selects the cleanup report in [BindResult](#type-bindresult).

### Caller must

- Supply a valid initialized 176-byte context, a valid 32-byte IPv4 or IPv6 address and a writable 40-byte result. Supply separate, independently accessible, eight-byte aligned regions and enough space for the nested calls.
- Serialize access to the context and keep all three buffers live through return. Exclude callbacks, concurrent closes and conflicting socket or Winsock lifetime changes.
- Treat socket setup parameters, resource identities and outcomes as public. Retain the failure report until any uncertain ownership is reconciled. The [native requirements](../formal/shell-bind.md) describe these obligations.

### Function does

- Check capacity before committing to the attempt at the first native operation. After commit, report an OS failure in the result and leave the context intact.
- Require a nonblocking socket and, for IPv6, successful IPv6-only configuration. Request 4 MiB receive and send buffers. The OS may decline either request.
- On Windows, acquire a Winsock 2.2 reference and request suppression of WSAECONNRESET. Failure of that optional request does not abort the bind.
- On success, append the socket and the local address returned by `getsockname`. Publish the same address and the old count as the socket ID.

### Function never

- Replace an earlier entry or publish a socket after a mandatory setup failure.
- Retry an ambiguous close, retain a caller buffer or leave a native operation pending.

### Proof

The [bind reference](../../lean/Reference/QuicShellBind.lean) specifies the
socket list, provider calls and cleanup report for each possible reply.
The [`equal` proof](../formal/shell-bind.md) follows acquisition, configuration,
publication and error handling through the first return.

### Limits

- Stack of its own: 112 bytes on Linux x86-64, 144 bytes on Linux ARM64, 160 bytes on Linux RISC-V, 112 bytes on macOS x86-64, 144 bytes on macOS ARM64, 144 bytes on Windows x86-64, 144 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L2.
- Symbol: `quic_shell_bind` (`_quic_shell_bind` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `ctx`, `addr`, `result`.

## Function `quic_shell_send`

Sends the SEND actions of a step.

### Signature

```
quic_shell_send(ctx, actions) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | resource context | [`ShellContext`](#type-shellcontext) |
| `actions` | input | [`ByteList`](node.md#type-bytelist) of [`Action`](node.md#type-action) values |

### Returns

- `QUIC_OK`: Every SEND action went to the OS, or was dropped.

### Caller must

- Supply a stable, eight-byte aligned context with up to four distinct live nonblocking UDP sockets. Serialize access to the context and sockets until return.
- Supply a well-formed, readable action list from a successful step. Establish its extent independently. Keep it stable and separate from the shell stack. Each SEND payload must fit a signed 32-bit length.
- Treat list layout, kinds, socket IDs, active handles and address families as public. Authorize disclosure of each selected destination and exactly its payload bytes. Protect the rest of the list and control the timing of invocation.

### Function does

- Sends each SEND action with sendto, without blocking.
- Skips the other kinds, and a SEND with an unknown socket ID.

### Function never

- Sends padding, capacity bytes or the contents of another action.
- Changes the action list, closes a socket or retains an argument after return.
- Retries a failed send or claims that the peer received a datagram.

### Reference

- [Send requests](../../lean/Reference/QuicShellSend.lean) and [native UDP contracts](../formal/shell-udp.md).

### Effects

- A datagram the OS does not take is lost, as UDP allows.

### Proof

The [`equal` statements and send proofs](../formal/shell-udp.md#send-equality) cover every supported target.

### Limits

- Stack of its own: 96 bytes on Linux x86-64, 144 bytes on Linux ARM64, 160 bytes on Linux RISC-V, 96 bytes on macOS x86-64, 144 bytes on macOS ARM64, 144 bytes on Windows x86-64, 144 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L2.
- Symbol: `quic_shell_send` (`_quic_shell_send` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `ctx`, `actions`.

## Function `quic_shell_receive`

Adds a DATAGRAM event for each datagram waiting on the sockets.

### Signature

```
quic_shell_receive(ctx, events) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | resource context | [`ShellContext`](#type-shellcontext) |
| `events` | state | [`ByteList`](node.md#type-bytelist) of [`Event`](node.md#type-event) values |

### Returns

- `QUIC_OK`: The events hold what was waiting, while they had room.

### Caller must

- Supply a stable, aligned context with up to four distinct live nonblocking sockets. Serialize access until return.
- Supply an exclusively writable, well-formed event list. Establish the accessible extent independently of the size field. The offset and occupied byte count must be multiples of eight. Keep the buffer separate from the context, stack and code.
- Treat unused capacity and event padding as private. Read only the fields and payload of each published event.

### Function does

- Appends at the declared list offset plus the occupied byte count. Reads while at least 2112 bytes remain for a 64-byte header and up to `QUIC_RECEIVE_MAX` payload bytes.
- Moves to the next socket after an error or when nothing waits.

### Function never

- Moves the list part, changes its existing entries or publishes an event from a failed receive.
- Retains the event buffer after return.

### Reference

The [receive reference](../../lean/Reference/QuicShellReceive.lean) specifies
the socket order, each receive attempt and the occupied length after each
reply.

### Proof

The [`equal` statements and receive proofs](../formal/shell-udp.md#receive-equality)
cover each allowed reply through return on all seven targets, including
a successful empty datagram.

### Limits

- Stack of its own: 96 bytes on Linux x86-64, 144 bytes on Linux ARM64, 160 bytes on Linux RISC-V, 96 bytes on macOS x86-64, 144 bytes on macOS ARM64, 144 bytes on Windows x86-64, 144 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L2.
- Symbol: `quic_shell_receive` (`_quic_shell_receive` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `ctx`, `events`.

## Function `quic_shell_wait`

Requests a wait for socket readiness or the monotonic deadline, capped at 60 seconds per request.

### Signature

```
quic_shell_wait(ctx, until) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | resource context | [`ShellContext`](#type-shellcontext) |
| `until` | input | u64: monotonic microseconds |

### Returns

- `QUIC_OK`: The wait ended.

### Caller must

- Provide a stable, aligned context of at least 176 bytes with at most four distinct active sockets and an aligned eight-byte deadline. Keep the sockets open and serialize context access for the duration of the wait.

### Function does

- Linux: ppoll, in microseconds.
- macOS: poll, rounded up to a millisecond.
- Windows: WSAPoll, rounded up to a millisecond. Use Sleep when no socket is open or WSAPoll fails.
- A failed Linux clock read or a zero macOS time ends the wait without polling. An interrupted wait may return early. The caller checks readiness and the deadline again.

### Function never

- Consumes a datagram, changes the socket list or closes a socket.
- Requests a timeout longer than 60 seconds for a single poll or sleep.

### Reference

- [Wait requests](../../lean/Reference/QuicShellWait.lean) and [platform contracts](../formal/shell-time.md).

### Proof

[The `equal` statements and proofs](../formal/shell-time.md#wait-equality) cover all seven targets.

### Limits

- Stack of its own: 128 bytes on Linux x86-64, 160 bytes on Linux ARM64, 176 bytes on Linux RISC-V, 96 bytes on macOS x86-64, 128 bytes on macOS ARM64, 176 bytes on Windows x86-64, 160 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L2.
- Symbol: `quic_shell_wait` (`_quic_shell_wait` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `ctx`, `until`.

## Function `quic_shell_clock`

Reads the time and random bytes.

### Signature

```
quic_shell_clock(tick) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `tick` | output | [`Tick`](node.md#type-tick) |

### Returns

- `QUIC_OK`: The tick is filled.
- `QUIC_OS_ERROR`: An OS call failed.

### Caller must

- Provide 48 exclusive bytes aligned to eight, separate from the code, stack and import slots. Supply the stack and platform resources in the [boundary contract](../formal/shell-time.md).
- Keep the buffer private, including any partial writes. Discard the whole output on error.

### Function does

- Linux: clock_gettime CLOCK_MONOTONIC and CLOCK_REALTIME, and getrandom.
- macOS: clock_gettime_nsec_np CLOCK_MONOTONIC and CLOCK_REALTIME, and getentropy.
- Windows: [quic_shell_now](#function-quic_shell_now), GetSystemTimeAsFileTime and BCryptGenRandom.
- A successful call writes the monotonic microsecond count, Unix seconds and all 32 entropy bytes. Linux continues after a positive short read and returns an error on zero progress. A zero macOS time is treated as an error.

### Function never

- Reports success with an incomplete tick or requests entropy after a failed time read.
- Retains an output pointer or branches on the values of entropy bytes.

### Reference

- [Tick reference](../../lean/Reference/QuicShellClock.lean) and [platform contracts](../formal/shell-time.md).

### Proof

[The `equal` statements and proofs](../formal/shell-time.md#clock-equality) cover every supported target, including short reads and provider failures.

### Limits

- Stack of its own: 80 bytes on Linux x86-64, 112 bytes on Linux ARM64, 128 bytes on Linux RISC-V, 64 bytes on macOS x86-64, 96 bytes on macOS ARM64, 96 bytes on Windows x86-64, 112 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L2.
- Symbol: `quic_shell_clock` (`_quic_shell_clock` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `tick`.

## Function `quic_shell_close`

Requests closure of every active socket and records each outcome.

### Signature

```
quic_shell_close(ctx) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | resource context | [`ShellContext`](#type-shellcontext) |

### Returns

- `QUIC_OK` means the context has no active entries and all requests have a recorded result. A native close or cleanup can have failed.

### Caller must

- Provide exclusive access to a live, 8-byte aligned ShellContext. Establish its actual size independently, at least 176 bytes. Its size word matches that extent. Keep it separate from code, loader storage and stack.
- Supply a count from zero through four with that many distinct, owned UDP sockets. Use zero-extended nonnegative file descriptors on Unix. Hold one Winsock startup reference per Windows socket.
- Quiesce users of these sockets, including pending operations. Serialize Windows startup and final cleanup as described in the [native boundary](../formal/quic-shell-close.md).
- Save the count before calling. Inspect the retired entries and reconcile unresolved resources before discarding or reusing their records. Never retry a close on the strength of an error code alone.
- Treat the count, socket identities, placement, invocation timing and native outcomes as public. Protect the other context bytes and private stack.

### Function does

- Visits the active slots in order. Requests one close per socket. On Windows it also requests one WSACleanup per slot after recording the closesocket result.
- Keeps the socket identity and writes the [native results](#type-shellcontext) into the retired address. Transfers responsibility for uncertain outcomes to the caller.
- Sets the count to zero after the last result, including on partial failure. Closing an empty context makes no native requests and preserves all reports.

### Function never

- Retries a request, skips later slots on an error or reads an inactive entry.
- Changes a descriptor, the size word or bytes outside the count and the specified report fields of active entries in the context.
- Returns a nonzero status after a native effect, retains a context pointer or submits asynchronous work.

### Reference

- [Shutdown reference](../../lean/Reference/QuicShellClose.lean) and [platform contracts](../formal/quic-shell-close.md).

### Proof

[The `equal` shutdown proof](../formal/quic-shell-close.md) covers all seven shell targets, including the empty context and every permitted native result.

### Limits

- Stack of its own: 64 bytes on Linux x86-64, 96 bytes on Linux ARM64, 112 bytes on Linux RISC-V, 64 bytes on macOS x86-64, 96 bytes on macOS ARM64, 96 bytes on Windows x86-64, 96 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L2.
- Symbol: `quic_shell_close` (`_quic_shell_close` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `ctx`.

## Function `quic_shell_sockaddr`

Builds a native socket address.

### Signature

```
quic_shell_sockaddr(addr, dst, length) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `addr` | input | Well-formed [`Address`](node.md#type-address) |
| `dst` | output | 32 bytes |
| `length` | output | u64 |

### Caller must

Supply a well-formed address and independently accessible, disjoint,
8-byte aligned buffers with the extents above. Keep the input stable and
both outputs exclusively writable until return.

### Function does

- Writes the native IPv4 `sockaddr_in` or IPv6 `sockaddr_in6` at the start of `dst`. The UDP port and IP bytes are in network order.
- The first two bytes are the native little-endian address family on Linux and Windows. On macOS they are the one-byte native length and one-byte native address family, in that order.
- Zeroes IPv4 padding, IPv6 flow information and scope ID, and the bytes after the native structure through byte 31.
- Writes 16 (IPv4) or 28 (IPv6) to `length` and returns status 0.
- All buffers must be 8-byte aligned and disjoint with the fixed extents above. The function does not make OS calls.

### Function never

Reads prior output contents, calls the OS or retains any pointer.

### Proof

[`equal` covers the seven shell targets](../formal/quic-shell-sockaddr.md).

### Limits

- Stack of its own: 8 bytes on Linux x86-64, 0 bytes on Linux ARM64, 0 bytes on Linux RISC-V, 8 bytes on macOS x86-64, 0 bytes on macOS ARM64, 8 bytes on Windows x86-64, 0 bytes on Windows ARM64 (x86-64 return address included).

### ABI

- Role: L0.
- Symbol: `quic_shell_sockaddr`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `addr`, `dst`, `length`.
- Outputs: `dst`, `length`.

## Function `quic_shell_address`

Reads a native socket address.

### Signature

```
quic_shell_address(sockaddr, dst) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `sockaddr` | input | native IPv4 (16 bytes) or IPv6 (28 bytes) socket address |
| `dst` | output | [`Address`](node.md#type-address) (32 bytes) |

### Caller must

Supply a valid native family and matching address. Keep the input stable and the output exclusively writable through return. The buffers must be disjoint, live and 8-byte aligned.

### Function does

- Writes family 4 or 6 and the decoded UDP port as little-endian 64-bit integers.
- Copies the four or sixteen IP bytes in network order and zeroes the remaining IPv4 padding.
- Returns status 0.

### Function never

Reads prior output contents, retains pointers, calls the OS or copies flow information or scope IDs.

### Proof

[`equal` covers the seven shell targets](../formal/quic-shell-address.md).

### Limits

- Stack of its own: 8 bytes on Linux x86-64, 0 bytes on Linux ARM64, 0 bytes on Linux RISC-V, 8 bytes on macOS x86-64, 0 bytes on macOS ARM64, 8 bytes on Windows x86-64, 0 bytes on Windows ARM64 (x86-64 return address included).

### ABI

- Role: L0.
- Symbol: `quic_shell_address`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `sockaddr`, `dst`.
- Outputs: `dst`.

## Function `quic_shell_fcntl`

Applies a descriptor option to the newly opened UDP socket on macOS.

### Signature

```
quic_shell_fcntl(request, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `request` | input | Three consecutive u64 fields, descriptor at 0, command at 8 and value at 16 |
| `result` | output | u64 holding the zero-extended low 32 bits of the native return |

### Returns

- `QUIC_OK` after recording either native outcome.

### Caller must

- Supply a readable 24-byte request and writable eight-byte result, both aligned to eight bytes and disjoint from one another, the private stack, loader data and code.
- Exclusively own the fresh UDP descriptor and supply it as a nonnegative signed 32-bit number.
- Use either `F_SETFL` with `O_NONBLOCK` or `F_SETFD` with `FD_CLOEXEC`.
- Provide the native stack allowance and meet the [macOS boundary requirements](../formal/macos-fcntl.md). All fields, addresses and outcomes are public.

### Function does

- Call libSystem once with the requested descriptor and option. Pass the variadic value on the stack on ARM64 and in RDX with AL zero on x86-64.
- Record zero on success or 4294967295 on error. Only success establishes the requested flag. The caller closes the descriptor on a native error.

### Function never

- Changes the request, reads prior output contents, keeps either pointer or transfers descriptor ownership.

### Proof

- `equal` covers both callers, the Mach-O stub and synchronous native operation through the first return. The `Expected` statements for [ARM64](../../lean/Expected/QuicShellFcntlARM64.lean) and [x86-64](../../lean/Expected/QuicShellFcntlX86.lean) use the [descriptor reference](../../lean/Reference/QuicShellFcntl.lean).

### Limits

- Stack of its own is 16 bytes on macOS x86-64 including the incoming return address and 32 bytes on macOS ARM64. Add the native stack allowance and another eight bytes on x86-64 for the outgoing return address.

### ABI

- Role: L0.
- Symbol: `quic_shell_fcntl`, local to its object.
- OS: macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). The libSystem call uses the native convention.
- Argument order: `request`, then `result`.
- Outputs: `result`.

## Function `quic_shell_wsa_start`

Requests Winsock 2.2 for a pending bind.

### Signature

```
quic_shell_wsa_start() -> status
```

### Returns

- Zero on success. Otherwise the unsigned low 32 bits of the WSAStartup error code, extended to u64.

### Caller must

- Use the Windows 10 Winsock 2.2 profile with synchronous startup, outside DLL initialization. Serialize the use and cleanup of each acquired reference.
- Supply the aligned stack and loader bindings in the [Windows requirements](../formal/windows-winsock.md). Treat startup, its result and its timing as public.

### Function does

- Calls WSAStartup once with version 0x0202 and a private WSADATA buffer.
- On success, transfers one startup reference to the caller. Bind must balance it with WSACleanup on failure or transfer it to the socket on success. Closing that socket balances the reference.

### Function never

- Retains the private buffer, opens a socket or calls WSACleanup.
- Transfers a startup reference on failure.

### Proof

- `equal` covers the synchronous Windows profile through the first return, including its PE import thunk. The `StartupExpected` statements for [ARM64](../../lean/Expected/QuicWinsockARM64.lean) and [x86-64](../../lean/Expected/QuicWinsockX86.lean) use the [Winsock reference](../../lean/Reference/QuicWinsock.lean).

### Limits

- Stack of its own is 464 bytes on x86-64 including the incoming return slot and 432 bytes on ARM64. Reserve another eight bytes for the x86-64 native call's return slot and the platform's native stack allowance.

### ABI

- Role: L0.
- Symbol: `quic_shell_wsa_start`, local to its object.
- OS: Windows.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). The API call uses the native library ABI.

## Function `quic_shell_no_connreset`

Requests suppression of WSAECONNRESET for UDP reads.

### Signature

```
quic_shell_no_connreset(socket, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `socket` | input | 8 bytes holding the little-endian native SOCKET value |
| `result` | output | 8 bytes for the zero-extended low 32 bits of the WSAIoctl result |

### Returns

- Zero after the attempt, including when Winsock rejects the option. The result is 0 on success and 0xffffffff on SOCKET_ERROR.

### Caller must

- Own a newly created UDP socket with an active Winsock reference and exclusive access to its configuration. Use the synchronous [Windows profile](../formal/windows-winsock.md).
- Provide separate aligned buffers outside the private stack and code. Treat the handle, buffer addresses, operation, result and timing as public.

### Function does

- Calls WSAIoctl once with SIO_UDP_CONNRESET and a four-byte FALSE. It supplies no output payload, overlapped operation or completion routine.
- Reports the native outcome through `result`. Bind can proceed in either case. If bind subsequently fails it must close the provisional socket.

### Function never

- Changes the input, takes ownership of the socket or retains either pointer.
- Submits pending work or installs a callback.

### Proof

- `equal` covers the synchronous Windows profile through the first return, including its PE import thunk. The `ResetExpected` statements for [ARM64](../../lean/Expected/QuicWinsockARM64.lean) and [x86-64](../../lean/Expected/QuicWinsockX86.lean) use the [Winsock reference](../../lean/Reference/QuicWinsock.lean).

### Limits

- Stack of its own is 96 bytes on x86-64 including the incoming return slot and 48 bytes on ARM64. Reserve another eight bytes for the x86-64 native call's return slot and the platform's native stack allowance.

### ABI

- Role: L0.
- Symbol: `quic_shell_no_connreset`, local to its object.
- OS: Windows.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). The API call uses the native library ABI.
- Argument order: `socket`, then `result`.

## Function `quic_shell_now`

Reads the monotonic time on Windows.

### Signature

```
quic_shell_now(output) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `output` | output | u64, microseconds |

### Returns

- `QUIC_OK` after storing the time.

### Caller must

- Provide an aligned, writable eight-byte buffer outside the private stack, code and import slots.
- Meet the [Windows counter and stack requirements](../formal/windows-counter.md). The readings, their timing and all addresses are public.

### Function does

- Calls QueryPerformanceCounter and QueryPerformanceFrequency once each, in that order.
- Writes the counter times 1,000,000 divided by the frequency, rounded down, in little-endian order.

### Function never

- Retains the output pointer or modifies the caller's other storage.
- Rounds upward or drops whole seconds during conversion.

### Proof

- `equal` covers both incoming call sites, the two synchronous Windows calls and their PE thunks through the first return. The `Expected` statements for [ARM64](../../lean/Expected/QuicShellNowARM64.lean) and [x86-64](../../lean/Expected/QuicShellNowX86.lean) use the [counter reference](../../lean/Reference/QuicShellNow.lean).

### Limits

- The x86-64 frame uses 64 bytes including the incoming return slot. Reserve another eight bytes for the native return address. The ARM64 frame uses 48 bytes. Both require additional native stack space.

### ABI

- Role: L0.
- Symbol: `quic_shell_now`, local to its object.
- OS: Windows.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). The counter APIs use the native convention.
- Argument order: `output`.

## Type `ShellContext`

The UDP sockets of the shell.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes the caller gives: at least `QUIC_SHELL_SIZE` |
| 8 | `count` | u64 | Active sockets, at most four |
| 16 | `sockets` | 4 entries of 40 bytes | Each: the native socket (u64), then its local [`Address`](node.md#type-address) |

### Rules

- Size: `QUIC_SHELL_SIZE` (176) bytes.
- The socket ID of an entry is its index.
- The caller keeps it in place while sockets are open.
- After close, entries below the old count retain their socket word. The local address is no longer valid. Offset 8 in each such entry holds the Linux raw signed 64-bit close result or the macOS or Windows signed 32-bit close result. Windows also stores the signed 32-bit WSACleanup result at offset 12. All fields are little-endian. Zero indicates success for each operation. Other entry bytes keep their previous values.


## Type `BindResult`

A 40-byte result with two layouts. Read the socket word first.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `socket` | u64 | Socket ID on success or `QUIC_NONE` on OS failure |
| 8 | `local` | [`Address`](node.md#type-address) | Local address on success |

When the socket word is `QUIC_NONE`, the next four little-endian words replace `local`.

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 8 | `handle` | u64 | Native socket used for close, or `QUIC_NONE` if none was acquired |
| 16 | `close_result` | u64 | Raw Linux close return word or low 32 bits of the macOS or Windows result with zero high bits |
| 24 | `cleanup_result` | u64 | Low 32 bits of WSACleanup with zero high bits |
| 32 | `started` | u64 | One if Winsock startup succeeded and cleanup ran, otherwise zero |

Unattempted releases have a zero result. A failed release can leave ownership uncertain. The handle is diagnostic and may already have been reused.

## Test vectors

- [Bind vectors](../../tests/runner/shell_bind_vectors.c) check socket setup, both address families, context capacity, mandatory and optional failures and native cleanup reports.

- [Linked close vectors](../../tests/runner/shell-close-vectors.py) check zero through four sockets, exact reports, untouched bytes and a second close. Linux uses real UDP descriptors. The macOS and Windows cases exercise all success and failure combinations with controlled providers.

- Shell loop test
  - File: [tests/shell/loop.c](../../tests/shell/loop.c): two nodes in one process over 127.0.0.1, on every target.
- transport-interop of libp2p/test-plans
  - File: [tests/interop/](../../tests/interop/): the Linux shell.

## Results

<!-- CI generates the tick table for each function here. -->

### `quic_shell_init`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `quic_shell_bind`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_shell_send`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `quic_shell_receive`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_shell_wait`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `quic_shell_clock`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `quic_shell_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `quic_shell_sockaddr`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_shell_address`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_shell_fcntl`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  |  |

### `quic_shell_wsa_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  |  |

### `quic_shell_no_connreset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  |  |

### `quic_shell_now`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  |  |

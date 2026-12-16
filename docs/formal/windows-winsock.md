# Windows Winsock helper boundary

The Windows 10 profile uses the two named, synchronous WS2_32 operations
listed in [the dependency manifest](../../platform/deps.sh).
The requirements use the Microsoft SDK documentation for
[WSAStartup](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/winsock/nf-winsock-wsastartup.md)
and [WSAIoctl](https://github.com/MicrosoftDocs/sdk-api/blob/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content/winsock2/nf-winsock2-wsaioctl.md),
and the [UDP reset control](https://github.com/MicrosoftDocs/win32/blob/bc82a65f74ef2c4f2f44a3d7db5f7cfebfdc3583/desktop-src/WinSock/winsock-ioctls.md).

## Permissions and effects

The caller serializes use of each resource and provides backed, committed
stack space for the wrapper, the native API and its internal calls. The
profile assumes ordinary RAM, no aliases that bypass the buffer grants,
no conflicting threads, no callbacks into the application and normal
synchronous completion. Waiting time and the provider's internal resource
bounds are platform assumptions. No borrowed memory survives a return.

* Startup requests version 2.2 from a provider supporting it. Its WSADATA
  region holds 408 bytes within a 416-byte reservation. On success the
  caller owes one WSACleanup. A failed startup gives it no reference.
  The version assumption excludes older providers that negotiate down.
* The control operates on an exclusively owned UDP socket with an active
  startup reference. It passes a four-byte zero for SIO_UDP_CONNRESET,
  no output payload, a writable four-byte count, and null overlapped and
  completion pointers. Success disables reset reporting. On rejection
  the caller cannot rely on suppression. Neither outcome closes the socket.
  The enclosing bind discards the optional result and tolerates either mode.

Each API may use native stack space below the call, OS-owned memory and
per-thread error state, clobber volatile registers and write its documented
destinations. Windows x64 also owns the 32-byte home area. The caller
retains the other frame slots including the ARM64 frame record and saved
result pointer. The native return defines the low 32 bits of the integer
register. The helpers explicitly clear the upper half. Native nonvolatile
state, caller stack alignment, return control and the loader's bindings
must survive the API call.

## Execution boundary

The Windows loader must resolve the import address table slots to the
named APIs, preserve them throughout each call and map code at the declared
page-aligned slide. The direct call and the PE import thunk run in the
library instruction model. Only the final transfer into the resolved API
starts the abstract OS operation. Address, control, operation and status
are public. Timing assumes value-independent instruction costs for the
same public trace. It excludes the time spent in the OS and provider.

The [boundary vectors](../../tests/runner/winsock-vectors.py) preserve
the linked code bytes and the relative positions of the functions, import
thunks and slots. The test loader substitutes
[test providers](../../tests/runner/winsock_vectors.c) that check native
arguments, touch the output ranges and supply success and failure results
with dirty high register bits. This tests the adapter in isolation. Actual
Windows loader and provider behavior remain platform assumptions.

## Build and trust inventory

The [import checker](../../tests/verification/check_winsock.py) reads the
reviewed Lean image and checks the native call, return offset, thunk and
named import slot in the linked PE file. The
[placement checker](../../tests/verification/check_registered_leaves.py)
checks the incoming call, setup, continuation, instruction boundaries,
mapped bytes and relocation exclusions. The trusted tools include the
pinned LLVM disassembler, the x86 instruction map, Python PE parsers,
Lean image extraction and comparison code. A matching import table still
requires the runtime loader assumptions above.

Both wrappers are Windows-only. Each registered proof requires the PE
artifact for its ISA. The verifier checks that the symbol is absent on
the five other targets. It emits no RV64 proof record for these helpers.

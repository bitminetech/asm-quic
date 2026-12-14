# Native socket address decoding

The [reference](../../lean/Reference/QuicShellAddress.lean) uses pinned
EthLib byte ordering to decode the UDP port. Native family values and field
positions follow Linux [socket.h](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/include/linux/socket.h)
and its UAPI linux/in.h and linux/in6.h, Darwin [socket.h](https://github.com/apple-oss-distributions/xnu/blob/bb611c8fecc755a0d8e56e2fa51513527c5b7a0e/bsd/sys/socket.h)
and that revision's bsd/netinet/in.h and bsd/netinet6/in6.h, and the Windows
[SDK definitions](https://github.com/MicrosoftDocs/sdk-api/tree/656e9656bfaef34dd29cd7ee9e1146aec17e924c/sdk-api-src/content)
for ws2def SOCKADDR_IN and ws2ipdef SOCKADDR_IN6_LH and SOCKADDR_INET.
The native layouts and family constants are trusted inputs.

The [baseline](../../lean/Expected/QuicShellAddressContract.lean) uses
the first arrival at the caller's continuation. It checks every output
byte, the memory frame, the ABI and the exact sequence of fetched
instruction addresses, reads and writes. The last write completes the IP address.

| Profile | Expected statements | Proofs |
|---|---|---|
| [ARM64](../../lean/Expected/QuicShellAddressARM64Baseline.lean) | LinuxExpected, MacosExpected, WindowsExpected | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicShellAddressARM64Equal.lean) |
| [x86-64](../../lean/Expected/QuicShellAddressX86_64Baseline.lean) | LinuxExpected, MacosExpected, WindowsExpected | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicShellAddressX86_64Equal.lean) |
| [RV64](../../lean/Expected/QuicShellAddressRISCV64Baseline.lean) | LinuxExpected | [linux_equal](../../lean/Proofs/QuicShellAddressRISCV64Equal.lean) |

The trusted caller provides a well-formed address and independent, aligned
extents of 16 or 28 readable bytes for IPv4 or IPv6 respectively and 32
exclusively writable bytes. Both remain live and separate through return. The internal ABI applies
also on Windows. The caller establishes stack alignment and the return
address. The only stack use is the 8-byte x86-64 return slot. The
environment supplies stable ordinary RAM, executable code and permissions,
including readable stack bytes. It prevents conflicting calls, callbacks,
DMA and aliases. On RV64 it provides translation and ordinary RAM grants,
contiguous output backing, protected page tables and no physical synonyms
with code or input. The frame there compares physical memory. Fetch widths
include aligned four-byte Sail fetches even at compressed instructions.

The loader preserves the registered addresses modulo the admitted slide.
[Extraction](../../tests/verification/check_shell_leaves.py) and
[linked comparison](../../tests/verification/check_registered_leaves.py)
trust pinned LLVM, the executable range readers and instruction decoders.
They check the loop executable for each OS, including setup and continuation
bytes at both bind sites and the receive site. Caller preconditions remain external obligations.
This leaf makes no calls, issues no OS operation and retains no resources.

The caller treats family, entry and buffer addresses, stack and continuation
as public. The output intentionally reveals the portable family, port and
address, with zero padding. Under value-independent instruction and ordinary
RAM costs at fixed machine history, equal public inputs have equal trace
cost. No cache or speculative execution guarantee is made. Each call
retires at most 24 instructions and succeeds with the declared extents.
[Linux vectors](../../tests/runner/shell_address_vectors.c) cover both
families and all ports with nonzero initial contents and guards.

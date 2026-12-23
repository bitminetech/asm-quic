# Installing Initial keys

[`quic_initial_install`](../reference/packets.md#function-quic_initial_install)
takes a connection and an aligned 32-byte connection ID record. The
caller establishes a length from 0 through 20 and a connection role
of 0 or 1. This internal operation has no status result or failure
path for valid inputs.

The [reference](../../lean/Reference/QuicInitialInstall.lean) uses the
same client and server records as [Initial derivation](quic-initial-derive.md).
Each record contains the key, IV, four zero bytes and header protection key.

| Local role | RX at connection +616 | TX at connection +664 |
|---|---|---|
| Client (0) | Server record | Client record |
| Server (1) | Client record | Server record |

After both transfers, the wrapper sets bits 0 and 1 of the little-endian
word at connection +344. The [memory proof](../../lean/Proofs/QuicInitialInstallMemory.lean)
preserves every other byte outside the stack, including the input record.
The [entry constraints](../../lean/Expected/QuicInitialInstallMemory.lean)
allow the record inside the connection at +104 or +232, or elsewhere
away from the writes. The stack, program and literal pool must have the
specified separation and permissions.

## Execution and disclosure

Each proof follows the prologue, the nested derivation, two aligned
48-byte copies, the flag update and the ABI return. The trace contains
the instruction and data access observations of the wrapper and all
three nested calls. The public values are code placement, stack and
connection addresses, record pointer, role, ID length and return
address. RISC-V also fixes the address mapping. In particular, the
two executions can differ in ID bytes and prior flags. The role
controls the key addresses and may affect the branch path.

| ISA | Local stack bytes | Maximum stack bytes including calls | Event bound |
|---|---:|---:|---:|
| x86-64 | 208 | 2144 | 784354 |
| ARM64 | 208 | 2112 | 412431 |
| RISC-V | 224 | 2272 | 753543 |

The bounds include the x86-64 return address. The model covers the
architectural observations above. The caller protects the resulting
keys and stack residue and prevents concurrent interference.
The [witnesses](../../lean/Proofs/QuicInitialInstallRegistered.lean)
cover buffer geometry, valid roles and lengths, and distinct nonempty
payloads. Execution assumes the machine entry and nested call grants.

## Linked checks

The [checker](../../tests/verification/check_initial_install_linked.py)
binds the complete wrapper to its linked placement and the call windows
in `quic_accept`, `quic_on_retry` and `quic_on_dial`. It matches the three
outgoing calls to the registered derivation and copy in the same runner.
The RISC-V fetch image includes two bytes after the compressed return.

The [Lean vectors](../../tests/verification/QuicInitialInstallReferenceVectors.lean)
cover both roles. The [harness](../../tests/verification/quic_initial_install_vectors.c)
compares all 1024 bytes of the arena for each of 1284 inputs in eight
layouts, including both in-connection records and external storage.
The [linked tests](../../tests/verification/check_initial_install_linked_vectors.py)
run the seven core images on Linux, using QEMU for ARM64 and RISC-V.
They exclude the native macOS and Windows loaders.

# Public Initial key derivation

[`quic_initial_keys`](../reference/packet-protection.md#function-quic_initial_keys)
reads an unsigned little-endian count from the first eight bytes of the
connection ID record. The [reference](../../lean/Reference/QuicInitialKeys.lean)
accepts counts from zero through 20. It feeds exactly that prefix of the
payload to [Initial key derivation](quic-initial-derive.md) and returns
status 0. Each 48-byte record holds a 16-byte key, a 12-byte IV, four
zero bytes and a 16-byte header protection key. The client record comes
first. A larger count returns status 2 without calling the child or
changing memory outside the private stack.

## Machine contract

The proofs start at the public core entry after the caller has selected
the function and transferred control. The caller supplies the core ABI
registers, aligned stack and valid return address. It provides a stable
32-byte input and an exclusive 96-byte output, both aligned to eight
bytes, separate from one another and the stack. Writes must be separate
from code and literals. The platform supplies instruction features,
mapped memory with the required permissions, the linked images and
constant pool, and the resources for the nested calls. RISC-V also
requires physical separation of the writable regions under its RAM map.

| Proof | Symbol bytes | Stack including child | Success instruction bound | Rejection instructions |
| --- | ---: | ---: | ---: | ---: |
| [x86-64](../../lean/Proofs/QuicInitialKeysX86_64Registered.lean) | 65 | 2,032 | 784,217 | 21 |
| [ARM64](../../lean/Proofs/QuicInitialKeysARM64Registered.lean) | 96 | 2,000 | 411,812 | 20 |
| [RISC-V](../../lean/Proofs/QuicInitialKeysRISCV64Registered.lean) | 84 | 2,160 | 752,822 | 35 |

The [paired execution contract](../../lean/Expected/QuicInitialKeysRegistered.lean)
fixes the target, code placement, stack pointer, argument addresses,
return address, count and RISC-V RAM mapping. Each run may have different
ID bytes, old output and workspace contents. The branch depends on the
public count. Both runs have the same instruction and memory access
trace, including the nested trace on success, so every cost computed
from that trace agrees. This model excludes speculation and physical
timing. The status is public. The caller protects the ID payload, keys,
volatile register contents and stack residue. It controls preparation,
invocation timing and subsequent use. Concurrent calls require stable
inputs and disjoint writable storage.

The [witnesses](../../lean/Proofs/QuicInitialKeysRegistered.lean) cover
buffer geometry, distinct payloads and the reference result at every
64-bit count. Machine execution assumes the platform and caller grants.

## Linked checks

The [checker](../../tests/verification/check_initial_keys_linked.py)
checks the public symbol, the runner's `abi_call` setup, indirect
instruction and continuation, and the call into the registered
`quic_initial_derive` in the same artifact. The caller supplies the
target address to the dispatcher. The RISC-V fetch image includes two
bytes after the final compressed return.

The [Lean vectors](../../tests/verification/QuicInitialKeysReferenceVectors.lean)
include 642 valid inputs and 11 invalid counts through the largest
unsigned 64-bit value. The [harness](../../tests/verification/quic_initial_keys_vectors.c)
compares status and all 256 arena bytes in eight layouts per input.
The [linked tests](../../tests/verification/check_initial_keys_linked_vectors.py)
run each of the seven core images on Linux with QEMU for ARM64 and
RISC-V. Native macOS and Windows loaders are outside these tests.

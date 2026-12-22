# TLS Finished serialization

[`quic_fin_message`](../reference/tls.md#function-quic_fin_message)
writes the handshake type 20 and a three-byte big-endian length of 32.
It calls [`quic_finished_mac`](quic-finished-mac.md) at the first byte
after that header and returns the address just past the message.

## Execution and memory

The [reference](../../lean/Reference/QuicFinMessage.lean) uses the initial
secret and transcript. The [postcondition](../../lean/Expected/QuicFinMessageMemory.lean)
specifies every message byte, the digest at TLS offset 616 and preservation
outside those two outputs and the private stack. The [composition proof](../../lean/Proofs/QuicFinMessageMemory.lean)
shows that writing the header preserves the MAC inputs and the child call
preserves the header.

| Proof | Image bytes | Wrapper instructions | Stack with callees |
| --- | ---: | ---: | ---: |
| [x86-64](../../lean/Proofs/QuicFinMessageX86_64Registered.lean) | 73 | 24 | 1,920 bytes |
| [ARM64](../../lean/Proofs/QuicFinMessageARM64Registered.lean) | 100 | 25 | 1,888 bytes |
| [RISC-V](../../lean/Proofs/QuicFinMessageRISCV64Registered.lean) | 96 | 40 | 2,032 bytes |

The [registered requirements](../../lean/Expected/QuicFinMessageRegistered.lean)
include the MAC budget for each transcript length. The ARM64 proof carries
memory permissions through the MAC so all saved pairs remain readable.
The RISC-V proof uses a two-byte fetch for the final compressed return.

## Entry and observations

The caller supplies initialized ABI registers, a valid return address,
the linked images and literal, an aligned private stack, a readable 32-byte
secret, a well-formed TLS block and exclusive writable output storage.
The TLS block extends through byte 8,167. Its transcript count at offset
720 is at most 7,440. The transcript starts at offset 728.
The platform supplies the permissions, instruction features and RAM mapping
required by the wrapper and the [MAC](quic-finished-mac.md). RISC-V requires
unique physical addresses for writable bytes. On ARM64 and RISC-V the MAC
destination at `dst + 4` is eight-byte aligned. The client and server
flight code places the message four bytes into TLS scratch on these ISAs.

The two runs share code placement, stack, TLS, secret and output addresses,
transcript length and return address. RISC-V also shares its mapping.
The proof produces one trace for both runs, including all nested calls,
with no requirement that the input bytes agree. It bounds modeled work
and equates any cost derived from those observations. Speculation and
elapsed hardware time are outside this model.

The witnesses cover each permitted transcript length, distinct secret bytes
and both separate storage and the stronger case where the secret starts
at the MAC output. The latter exceeds the ABI guarantee. These witnesses
establish buffer geometry and valid inputs. The machine and platform
assumptions remain conditions on execution.

## Built code and vectors

The [linked checker](../../tests/verification/check_fin_message_linked.py)
checks both callers and the outgoing call against the registered MAC in
the same artifact. The [Lean generator](../../tests/verification/QuicFinMessageReferenceVectors.lean)
produces 426 inputs, including padding boundaries and the maximum length.
The [harness](../../tests/verification/quic_fin_message_vectors.c) checks
the cursor and all 8,448 arena bytes at 18 layouts. Two layouts use the
actual client and server traffic secret offsets with aligned MAC output.
Additional cases exercise overlap and alignment outside the ABI.
The [slice runner](../../tests/verification/check_fin_message_linked_vectors.py)
executes all seven linked core images on Linux, using QEMU for ARM64 and
RISC-V. Native Windows and macOS loader behavior is outside this test.

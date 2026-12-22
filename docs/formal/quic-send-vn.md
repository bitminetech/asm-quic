# Version Negotiation response

The [reference](../../lean/Reference/QuicSendVN.lean) specifies the complete
SEND action. The [registration](../../lean/Expected/QuicSendVNRegistered.lean)
requires termination, the reference effect and a common trace for two valid
entries with equal public fields. It covers the seven runner profiles.

| Expected statement | Proofs | Function bytes | Bytes below entry SP with callees |
| --- | --- | ---: | ---: |
| [x86-64](../../lean/Expected/QuicSendVNX86_64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicSendVNX86_64Registered.lean) | 376 | 856 |
| [ARM64](../../lean/Expected/QuicSendVNARM64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicSendVNARM64Registered.lean) | 500 | 768 |
| [RISC-V](../../lean/Expected/QuicSendVNRISCV64Registered.lean) | [Linux](../../lean/Proofs/QuicSendVNRISCV64Registered.lean) | 434 | 864 |

The x86-64 caller supplies the incoming return word and clears the direction
flag. The RISC-V fetch image includes two extra padding bytes. The
[linked images](../../lean/Expected/QuicSendVNLinked.lean) fix the entry
and call coordinates. A trusted loader must preserve these mappings,
relocations and permissions throughout the invocation.

## Memory and capacity

The four header words at offsets 0, 8, 16 and 24 carry the destination ID
pointer, destination length, source ID pointer and source length. The event
provides the socket at offset 16 and the 32-byte address at offset 24. Scratch
offset 8 points to the action list. The list starts with the extent, data
offset 24 and used byte count. The random key starts at node offset 224 and
the counter at 256. All multibyte metadata words are little endian.

The proof reserves 80 to 120 bytes through `quic_action`. Failure returns
without a draw or any externally visible write. Success updates the count,
copies the route and writes the packet length. The first packet byte is the
drawn byte with bit 7 set. The next four bytes encode version zero, then come
the swapped length-prefixed IDs and the big-endian value one. The reservation
supplies zero padding to an eight-byte boundary. The [memory
effect](../../lean/Expected/QuicSendVNMemory.lean) fixes every appended byte
and the final count and counter. All bytes outside those regions and the
private stack retain their entry values.

The caller establishes the [x86-64](../../lean/Expected/QuicSendVNX86Entry.lean),
[ARM64](../../lean/Expected/QuicSendVNARM64Entry.lean) or
[RISC-V](../../lean/Expected/QuicSendVNRISCV64Entry.lean) entry conditions.
It must independently validate the ID lengths, spans and queue extent and
provide exclusive access to the queue, counter and private stack. Code and
other inputs must remain stable. The function makes no external callbacks.
The caller owns the committed queue record, including its delivery and
completion tracking. Scheduling, input preparation and use of the packet
remain the caller's confidentiality obligations.

## Observation and binding

The two entries agree on the stack and return addresses, header, event,
node and scratch addresses, ID addresses and lengths, and action list address,
extent and count. RISC-V also shares the address mapping. The key, counter,
socket, address and ID contents can differ. The trace covers instruction
locations and memory accesses, including aligned calls, inline copies,
reservation, random generation and the nested SHA-256 execution. The public
layout selects the capacity and alignment branches. The theorem equates the
traces and thus every cost computed from them. Packet bytes are outputs.
This model does not account for speculative execution or physical timing
effects beyond the recorded events.

The [linked check](../../tests/verification/check_send_vn_linked.py) checks
the incoming `quic_on_datagram` call and all five nested call sites against
the same runner and source revision. It requires matching prior proofs for
`quic_action`, `quic_copy` and `quic_random`, including the latter's SHA
image. See the [SHA-256 dependency](../models/sha256-dependency.md).
The entry conditions include mapped code and ordinary memory permissions.
On RISC-V the caller preserves backing for resident bytes and accounts for
physical aliases and the full nested stack.

## Witnesses and vectors

The registration exhibits linked addresses, a zero-slide reservation call,
stack and image separation, and reference inputs for both capacity outcomes
at all legal length pairs. These witnesses concern geometry and inputs.
Machine execution is conditional on the target entry and platform grants.

The [vector generator](../../tests/verification/QuicSendVNReferenceVectors.lean)
covers 441 length pairs at four capacities. Each target runs the 1,764 cases
at eight alignments. The comparison checks the complete action area, the
counter and the unchanged input regions.

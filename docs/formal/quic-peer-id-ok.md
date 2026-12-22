# Peer ID comparison

[`quic_peer_id_ok`](../reference/tls.md#function-quic_peer_id_ok) checks the
serialized host key against the expected peer ID. The [reference](../../lean/Reference/QuicPeerIDOk.lean)
uses an identity multihash through 42 bytes and a SHA-256 multihash from
43 through 128 bytes. The result is a full-width zero or one.

| Statement | Proof | Wrapper bytes | Stack below entry |
|---|---|---:|---:|
| [x86-64](../../lean/Expected/QuicPeerIDOkX86_64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicPeerIDOkX86_64Registered.lean) | 388 | 856 |
| [ARM64](../../lean/Expected/QuicPeerIDOkARM64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicPeerIDOkARM64Registered.lean) | 396 | 768 |
| [RV64](../../lean/Expected/QuicPeerIDOkRISCV64Registered.lean) | [Linux](../../lean/Proofs/QuicPeerIDOkRISCV64Registered.lean) | 302 | 848 |

The [linked images](../../lean/Expected/QuicPeerIDOkLinked.lean) record the
call from `quic_on_cert`, both copy sites, the [SHA-256 dependency](../models/sha256-dependency.md)
and the call to `quic_bytes_is`. The latter returns zero in the output
slot on a length mismatch and tail-calls `quic_equal` on equal lengths.
The wrapper loads that slot before restoring the saved registers.
The aligned TLS key and stack destinations force the linked copy path.
The two multihash header bytes precede an eight-byte aligned payload.

The [x86-64](../../lean/Expected/QuicPeerIDOkX86Entry.lean),
[ARM64](../../lean/Expected/QuicPeerIDOkARM64Entry.lean) and
[RV64](../../lean/Expected/QuicPeerIDOkRISCV64Entry.lean) entries specify
memory, code, return and platform assumptions. The x86-64 caller supplies
an additional eight-byte return word. RV64 uses the same physical mapping
for the two runs and requires ordinary RAM access and stable permissions
throughout each stack frame. RV64 instruction fetch includes two bytes
after the wrapper, copy and equality routines.

For fixed placement, stack pointer, TLS pointer, return address and both
lengths, two runs have the same modeled instruction and memory access
traces. The key, expected ID and match bit may differ. This covers the
comparison through return to the caller. The caller can branch on the
returned bit. The SHA segment has a bound of 16,000 modeled steps.
Outside SHA the bounds are 654 on x86-64, 1,035 on ARM64 and 768 on RV64.
The [input witnesses](../../lean/Proofs/QuicPeerIDOkRegistered.lean)
cover both outcomes and variation at each nonzero length. The geometry
proof places the TLS data, stack and five images simultaneously. Machine
execution assumes the ISA entry conditions.

The [vector generator](../../tests/verification/QuicPeerIDOkReferenceVectors.lean)
covers all 129 key lengths. The [linked runner check](../../tests/verification/check_peer_id_ok_linked_vectors.py)
executes 4,128 cases at two alignments per target.

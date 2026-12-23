# Initial key derivation

[`quic_initial_derive`](../reference/packet-protection.md#function-quic_initial_derive)
takes a validated destination connection ID. The [Lean definition](../../lean/Reference/QuicInitialDerive.lean)
uses the QUIC v1 Initial salt and the first zero to 20 bytes of the ID.
The count and unused bytes are excluded from the key material.

## Execution and memory

The wrapper uses two calls to `quic_copy` to prepare byte lists on its
private stack. Each has a 24-byte header and 48 bytes of total capacity.
The salt has length 20. The second length is the validated count.
The [linked HKDF implementation](../models/hkdf-dependency.md) extracts
the 32-byte Initial secret. The wrapper expands it twice with an empty
context, first with `client in` and then with `server in`. Each secret
feeds [packet key derivation](quic-derive-keys.md).

The [memory proof](../../lean/Proofs/QuicInitialDeriveMemory.lean) tracks
the output prefix and preservation outside the active stack and that
prefix. Both calls to expand use the same Initial secret. The client
record occupies offsets 0 through 47 and the server record occupies
offsets 48 through 95. Each contains a 16-byte key, a 12-byte IV, four
zero padding bytes and a 16-byte header protection key. The cursor at
return is the output address plus 96. There is no error path or OS call.

| Proof | Symbol bytes | Stack including children | Modeled instruction bound |
| --- | ---: | ---: | ---: |
| [x86-64](../../lean/Proofs/QuicInitialDeriveX86_64Registered.lean) | 429 | 1,936 | 784,192 |
| [ARM64](../../lean/Proofs/QuicInitialDeriveARM64Registered.lean) | 460 | 1,904 | 411,788 |
| [RISC-V](../../lean/Proofs/QuicInitialDeriveRISCV64Registered.lean) | 344 | 2,048 | 752,783 |

## Conditions and observations

The caller supplies an eight-byte aligned and readable 32-byte connection
ID record, an eight-byte aligned writable 96-byte destination and an
aligned private stack. The destination is separate from the ID, literal
pool, stack and code. The first eight bytes of the ID encode the count
in little-endian order. The caller validates this count before entry.
The caller also supplies ABI registers and a valid return address. The
platform supplies the loaded code, constant pool, instruction features,
memory permissions and nested call resources. On RISC-V the RAM mapping
and physical separation of writes are part of these grants.

The count, addresses and control flow are public. ID contents, derived
keys and intermediate bytes are treated as secret. The caller may
observe the output and returned cursor and must protect the keys,
stack residue and volatile registers. It must also keep preparation,
invocation timing and subsequent use independent of secret values.
Concurrent calls require disjoint writable regions and stable inputs.

Two executions share the target, code placement, stack and argument
addresses, count and return address. They also share the RAM mapping
on RISC-V. The instruction and memory-access traces agree across the
copies, Extract, both expansions, both packet key derivations and the
return. This covers differing ID contents and prior workspace bytes.
Costs computed from these traces agree. Speculation and wall-clock
time are outside the model.

The [witnesses](../../lean/Proofs/QuicInitialDeriveRegistered.lean)
cover the three stack layouts, both nested workspace layouts per side,
all valid lengths and distinct inputs at each nonzero length. Full
machine execution assumes the stated platform and caller conditions.

## Built code and tests

The [checker](../../tests/verification/check_initial_derive_linked.py)
binds the calls from `quic_initial_keys` and `quic_initial_install`,
the seven nested call sites and the 60-byte literal pool. It checks the
same linked artifact for the registered callees and HKDF dependency.

The [Lean generator](../../tests/verification/QuicInitialDeriveReferenceVectors.lean)
covers the example DCID from RFC 9001 Appendix A, the empty ID and
32 patterns at each length from one through 20. The [harness](../../tests/verification/quic_initial_derive_vectors.c)
checks all 256 bytes of the arena across eight layouts per input.
The [linked slice tests](../../tests/verification/check_initial_derive_linked_vectors.py)
run all seven core images on Linux, using QEMU for ARM64 and RISC-V.
They exclude native macOS and Windows loaders.

# Handshake traffic secrets and master secret

The [Lean reference](../../lean/Reference/QuicHandshakeKeys.lean) models
the TLS 1.3 key schedule without a PSK. It extracts the handshake secret
from the ECDHE shared secret. It applies [secret derivation](quic-derive-secret.md)
to the transcript through ServerHello with the labels `c hs traffic` and
`s hs traffic`, then [installs both directions](quic-install-keys.md).
A final expansion with `derived` and the empty transcript digest supplies
the salt for the master secret. The [memory proof](../../lean/Proofs/QuicHandshakeKeysFinish.lean)
allows the final extraction to overwrite this salt after consuming it.
An absent input key denotes 32 zero octets.

## Registered claim

For each platform, [`equal`](../../lean/Expected/QuicHandshakeKeysRegistered.lean)
requires a terminating execution from every admitted entry, exact outputs,
return control, restoration of the stack and saved registers, and equal
modeled observations for two runs with the same public inputs.

| Expected statement | Proof | Code bytes | Wrapper steps | Stack including calls |
| --- | --- | ---: | ---: | ---: |
| [x86-64](../../lean/Expected/QuicHandshakeKeysX86_64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicHandshakeKeysX86_64Registered.lean) | 191 | 45 | 1,728 |
| [ARM64](../../lean/Expected/QuicHandshakeKeysARM64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicHandshakeKeysARM64Registered.lean) | 176 | 44 | 1,696 |
| [RISC-V](../../lean/Expected/QuicHandshakeKeysRISCV64Registered.lean) | [Linux](../../lean/Proofs/QuicHandshakeKeysRISCV64Registered.lean) | 188 | 64 | 1,856 |

The execution budget adds two secret derivations at the input transcript
length, one installation, one expansion and two extractions to the wrapper steps.
The resulting bound is at most 2,400,000 modeled steps for lengths up to
7,440 bytes. The exact budgets appear in the expected statements.

## Entry conditions

The [caller](../reference/tls.md#function-quic_handshake_keys) supplies a 1,336-byte
connection region and a separate 8,168-byte TLS region. The 32-byte shared secret
starts at TLS offset 56. The TLS base is eight-byte aligned. The transcript length and data start at 720 and
728. The platform supplies the linked images, salt, digest, labels and
memory permissions for every child at the computed arguments. The proofs
establish the child arguments, return sites, stack bounds and preservation
of the saved slots.

| ISA | Entry | Execution |
| --- | --- | --- |
| x86-64 | [Canonical addresses, direction flag clear, 1,720 bytes below the return slot](../../lean/Expected/QuicHandshakeKeysX86Entry.lean) | [Fetched steps and calls](../../lean/Expected/QuicHandshakeKeysX86Outcome.lean) |
| ARM64 | [Aligned stack and readable and writable save area](../../lean/Expected/QuicHandshakeKeysARM64Entry.lean) | [Steps, permissions and calls](../../lean/Expected/QuicHandshakeKeysARM64Outcome.lean) |
| RISC-V | [Aligned stack, ordinary RAM and physical separation](../../lean/Expected/QuicHandshakeKeysRISCV64Entry.lean) | [Retirement and call grants](../../lean/Expected/QuicHandshakeKeysRISCV64Outcome.lean) |

The [sample proof](../../lean/Proofs/QuicHandshakeKeysRegistered.lean) constructs
buffers and a reader with the linked label bytes for both roles, every
permitted transcript length and distinct shared secrets. A loaded machine
satisfying the platform hypotheses remains an entry assumption.

## Effects and disclosure

| Region | Offset | Bytes | Effect |
| --- | ---: | ---: | --- |
| TLS | 88 | 32 | Handshake secret |
| TLS | 120 | 64 | Client and server handshake traffic secrets |
| TLS | 184 | 32 | Intermediate salt, then master secret |
| TLS | 616 | 32 | Transcript digest |
| Connection | 840 | 8 | Set bits 0 and 1 while preserving the remaining flags |
| Connection | 1112 | 96 | Receive and transmit records with key, IV, padding and header protection key |

The two runs agree on the role, transcript length, pointers, return site,
linked images and RISC-V mapping. The shared secret, transcript contents,
flags and previous output bytes may differ. Both runs return zero and
have the same modeled instruction and memory traces, including nested
calls. Any cost function on those traces therefore gives the same result.
The model excludes speculation, physical leakage and subsequent use of
secret data. The caller must protect residual stack and register contents.

## Binding and validation

The [checker](../../tests/verification/check_handshake_keys_linked.py)
matches the wrapper bytes, instruction boundaries, salt, empty digest,
three labels and incoming windows from `quic_server_flight` and
`quic_tls_message`. It checks each outgoing call against a registered
callee from the same artifact and source revision. Lean proves the relative
addresses under relocation. The loader, LLVM tools and extraction scripts
remain trusted.

The [Lean vector generator](../../tests/verification/QuicHandshakeKeysReferenceVectors.lean)
recomputes the salt and empty digest before emitting both roles at 213
transcript lengths, including 0 and 7,440. The
[harness](../../tests/verification/quic_handshake_keys_vectors.c) checks
the return register and all 10,496 arena bytes at 16 layouts per case.
The 47,712 comparisons cover native Linux x86-64, Linux ARM64 and RISC-V
under QEMU, and linked macOS and Windows core slices executed on Linux.
The slice tests exclude native loader behavior.

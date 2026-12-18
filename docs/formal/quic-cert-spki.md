# quic_cert_spki

The [certificate contract](../reference/certificates.md#function-quic_cert_spki)
accepts the unvalidated contents of a SubjectPublicKeyInfo SEQUENCE and
an independent length word. The external caller supplies the readable
extent, aligned buffers and exclusive access to the separate output.
Read-only inputs can overlap. The leaf writes a little-endian kind and
returns status zero, including when it rejects the encoding.

## Classification

The [reference](../../lean/Reference/QuicCertSpki.lean) uses ETHLIB's
DER reader, AlgorithmIdentifier parser and pinned public key and
named-curve identifiers. The [classification proof](../../lean/Proofs/QuicCertSpkiReference.lean)
reduces it to two canonical DER prefixes with exact total lengths.

The 89-byte P-256 content has a 21-byte AlgorithmIdentifier and a
BIT STRING with zero unused bits and an uncompressed point at offset 24.
The 42-byte Ed25519 form has no parameters and a 32-byte key at offset 10.
Point validity and signature checks occur later. Any other encoding
produces kind zero.

## Linked execution

The [shared model](../../lean/Expected/QuicCertSpkiBaseline.lean) binds the
two return sites in `quic_host_verify` and `quic_cert_check`. Registration
checks each linked image, the two argument setups and continuations.
The leaf makes no calls. The proofs cover every execution through the
first return under the corresponding pinned instruction model.

| ISA | Expected statements | Proofs | Maximum instructions |
|---|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicCertSpkiARM64Baseline.lean) | [Equal](../../lean/Proofs/QuicCertSpkiARM64.lean) | 33 |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicCertSpkiX86_64Baseline.lean) | [Equal](../../lean/Proofs/QuicCertSpkiX86_64.lean) | 20 |
| RV64 | [Linux](../../lean/Expected/QuicCertSpkiRISCV64Baseline.lean) | [Equal](../../lean/Proofs/QuicCertSpkiRISCV64.lean) | 37 |

The stack footprint is the incoming eight-byte return address on x86-64
and zero on the other two ISAs. The public projection contains the
certificate contents, length, locations and return address. Trace and
timing charges agree when those public inputs agree. The implementation
preserves bytes outside the result and preserves memory permissions.

The [reference vectors](../../tests/lean/QuicCertSpkiVectors.lean) and
[direct ABI vectors](../../tests/verification/quic_cert_spki_vectors.c)
check 33,615 cases per target. They vary the supplied length from 0 to
104 and try all 255 changes to each byte of both canonical forms. Changes
to key material after the format prefix leave the kind unchanged.

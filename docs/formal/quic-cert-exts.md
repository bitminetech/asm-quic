# quic_cert_exts

The [certificate contract](../reference/certificates.md#function-quic_cert_exts)
covers the content of the explicit extensions wrapper. The function returns
zero on all permitted calls. Acceptance writes one and the half-open range
of the libp2p extension value relative to the input after the skip. Rejection
clears all three words.

## Reference and policy

The [reference](../../lean/Reference/QuicCertExts.lean) uses the pinned
[ETHLIB extension reader](../../lean/Imports/ethlib/EthLib/Networking/Libp2p/TlsExtensions.lean)
for DER syntax, critical flags and duplicate detection. The
[policy proof](../../lean/Proofs/QuicCertExtsPolicy.lean) separates that
parsing from the local critical-extension rule. Exactly one libp2p OID
must occur. For other critical extensions the
[local policy](../reference/certificates.md#function-quic_ext_understood)
accepts six standard X.509 identifiers. Unknown noncritical extensions may
occur once. A repeated identifier rejects the whole input.

## Linked execution

The [link map](../../lean/Expected/QuicCertExtsLinked.lean) binds the
quic_cert_check call, five quic_der_next sites and the quic_ext_understood
site, including their setup and continuation bytes. The
[machine statements](../../lean/Expected/QuicCertExtsMachine.lean) cover
all permitted executions through the first return, including nested calls.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicCertExtsARM64Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicCertExtsARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicCertExtsX86Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicCertExtsX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicCertExtsRISCV64Machine.lean) | [linux_equal](../../lean/Proofs/QuicCertExtsRISCV64Complete.lean) |

## Resources and disclosure

The [contract](../../lean/Expected/QuicCertExtsContract.lean) separates the
output and stack writes from the inputs and code. Peak stack usage including
nested calls is 1,360 bytes on ARM64, 1,368 on x86-64 and 1,376 on RV64.
The [capacity proof](../../lean/Proofs/QuicCertExtsCapacity.lean) bounds
the duplicate table at 292 entries because each extension consumes at
least seven of the 2,048 input bytes. The
[loop budget](../../lean/Proofs/QuicCertExtsBudget.lean) charges the
identifier comparisons to bytes consumed, with a separate allowance
for rejection. The full bound is 10,000,000 instruction steps.

Buffer geometry and certificate bytes are public. Equal public inputs
give identical execution traces and charges, including the duplicate search.
Unrelated memory and initial register contents do not affect the result.

The [Lean vectors](../../tests/lean/QuicCertExtsVectors.lean) supply
expected results to the [direct tests](../../tests/verification/quic_cert_exts_vectors.c).
They exercise 1,642 cases at eight input offsets, including truncations,
duplicate identifiers, critical extensions, empty values and long lists.

# quic_der_int_get verification

The helper reads a canonical positive DER INTEGER at the supplied input
offset. Status 0 publishes the next offset. On acceptance it also publishes
the 32-byte big-endian magnitude. Protocol rejection publishes a zero next
offset. Status 1 reports an output shortage before any output write. The
canonical-prefix theorem identifies the consumed bytes with the pinned
ETHLIB DER encoding of the decoded positive value.
[Certificate contract](../reference/certificates.md#function-quic_der_int_get) ·
[Canonical-prefix requirements](../../lean/Requirements/QuicDerIntGet.lean)

The seven `Baseline.Equal` theorems cover first-return execution from the
linked image, independently supplied accessible extents, status and publication,
the register and memory frame, access safety, a public instruction and access
trace of at most 256 retirements, and absence of external actions. The trace
uses the public DER bytes and logical bounds. The entry contents of outputs,
spare input bytes and unrelated registers are outside the public projection.
RV64 reads and writes use the current guest RAM under the original invocation's
mapped grants. The caller supplies alignment, stable borrowed regions and
output separation.
[x86-64 statements](../../lean/Expected/QuicDerIntGetX86_64Baseline.lean) ·
[ARM64 statements](../../lean/Expected/QuicDerIntGetARM64Baseline.lean) ·
[RV64 statement](../../lean/Expected/QuicDerIntGetRISCV64Baseline.lean)

## Sealed replay inputs

| Artifact | SHA-256 |
|---|---|
| Independent reference `trusted/der-int-get-reference-d60ca6e/source.tar` | `15e085e0046a823f6cee9c5ed0124594bca02ee5c6afbc4fa035ac554e43bbfd` |
| Candidate-free expectations `trusted/der-int-get-expected-2844573/source.tar` | `eed24937290395ee48fa18c8c65dbc480b111d3844b25fa2f342d4c12a205e16` |
| ETHLIB DER and ByteOrder sources `trusted/der-int-put-ethlib-c8ebfed/source.tar` | `9025e628ee8728bcf727db3d8c57ac66249efbaa133107c7666196f3987cfbbe` |
| Linked runner manifest `trusted/artifacts-f0cbbfc/runners.json` | `6e583a1076f65ec057973efea3bee5b29e01d79832afd03ea13a501b18f85c76` |
| Linked function audit `integration/quic-der-int-get-linked-f0cbbfc.json` | `b59fb42779f11e0cddbae0725d6527375d48597e8a85eb11d0cee3108925840d` |
| Exact-image runtime log `integration/focused-images-f0cbbfc/quic_der_int_get.log` | `f004a192f5fd1a89dbb6ef2c6e42db8516ad6ee77aff83713da9a3c526e43cbd` |

The assembly was linked from `f0cbbfcdc2a484a10d3ebc25fc76e40487342b13`.
Each linked profile contains exactly two incoming direct calls from
`quic_der_sig_get`. The reader is a leaf. The isolated ELF runtime harness
ran 286,770 vectors per linked image. The Lean reference replay checks
65,280 positive ETHLIB encodings with truncation and independent output
shortages. [Runtime fixture](../../tests/runner/der_int_get_image_vectors.c) ·
[Lean vectors](../../tests/runner/lean/QuicDerIntGetVectors.lean)

| Linked bodies | Bytes | SHA-256 |
|---|---:|---|
| x86-64 Linux, macOS, Windows | 215 | `5d0eec73820690e9e830d7a1c67c3da1153af32adafb66c1fcaac4bbdf8f3ece` |
| ARM64 Linux, macOS, Windows | 256 | `23520cfb0b0c10aecc893c80687dc745cca811f573ffdbe09ef4d43efc20be4d` |
| RV64 Linux | 244 | `e4389f459c5682a9a252f7cbfc5512f8dd673ff3c4f1af98b8d5acd0ae8322b5` |

Run the replay on the proof host with Lean 4.29.1 and the sealed evidence
root. The script checks each theorem against its isolated expected type,
checks its axioms, runs `leanchecker --fresh`, and verifies code bytes and
incoming calls. [Replay script](../../tests/verification/replay_der_int_get_scoped.sh)

```bash
bash tests/verification/replay_der_int_get_scoped.sh x86_64 "$evidence_root" "$lean_bin"
bash tests/verification/replay_der_int_get_scoped.sh arm64 "$evidence_root" "$lean_bin"
bash tests/verification/replay_der_int_get_scoped.sh riscv64 "$evidence_root" "$lean_bin"
```

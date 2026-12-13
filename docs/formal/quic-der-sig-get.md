# quic_der_sig_get verification

The signature reader consumes a short-form DER SEQUENCE containing two
canonical positive INTEGERs. Successful parsing consumes the full input.
Status 0 publishes a found word. A malformed signature publishes zero and
keeps any scalar already written by a successful preceding INTEGER read.
Status 1 reports an independent output shortage before either output is
written. [Certificate contract](../reference/certificates.md#function-quic_der_sig_get)

Both directions of agreement with the pinned ETHLIB ECDSA scalar decoder
have passed exact statement and axiom checks and a fresh kernel replay.
The Lean vectors also cover truncation, independent output shortages and
partial scalar publication. [Independent reference](../../lean/Reference/QuicDerSigGet.lean) ·
[Expected statements](../../lean/Expected/QuicDerSigGetReference.lean) ·
[Reference replay](../../tests/verification/replay_der_sig_get_reference_scoped.sh)

The linked checker passed on all seven profiles. It checked the physical
function bytes, three incoming direct calls, both direct calls to the
sealed INTEGER reader, and the reader's linked body. The exact-image
runtime fixture passed 241,664 cases for each profile. [Linked checker](../../tests/verification/check_der_sig_get_linked.py) ·
[Exact-image fixture](../../tests/runner/der_sig_get_image_vectors.c) ·
[Reference vectors](../../tests/runner/lean/QuicDerSigGetVectors.lean)

The ARM64 machine model fetches from executable memory. Its candidate
proof derives live fetch from the linked wrapper bytes and embeds the
checked INTEGER execution at either registered call given the callee
entry conditions. The wrapper still needs to establish those conditions
from its own fetched instructions and prove the full machine
`Baseline.Equal` obligations. The x86-64 and RV64 wrapper proofs are
also pending. [ARM64 expected statements](../../lean/Expected/QuicDerSigGetARM64Baseline.lean) ·
[ARM64 callee composition](../../lean/Proofs/QuicDerSigGetARM64Integer.lean)

## Sealed evidence

| Artifact | SHA-256 |
|---|---|
| Independent reference and expected statements `trusted/der-sig-get-reference-expected-1e82a08/source.tar` | `bd539fc1ee75fceecd6a20a53082edd71a1cb1c74450812bc2056b55d1a8576e` |
| Candidate-free ARM64 closure `trusted/der-sig-get-expected-23d3f66/source.tar` | `5ce468b93ba80b6f64d0c931dba0d0b52bc0f554c35630f8f547ad5dc3d1ee30` |
| Full ETHLIB DER and ByteOrder sources `trusted/der-int-put-ethlib-c8ebfed/source.tar` | `9025e628ee8728bcf727db3d8c57ac66249efbaa133107c7666196f3987cfbbe` |
| Checked INTEGER with linked-address overlay `trusted/der-sig-get-callee-f5d6609/source.tar` | `618f85ef2329e69ed50040065a4b110ae26beb83c05495833ff6bbb541d35dd5` |
| Runner manifest `trusted/artifacts-f5d6609/runners.json` | `1b1fe14cb335062b9c0c7d43ce3e235c9db3c653028410c82489304f5849d2a8` |
| Signature reader linked audit `integration/quic-der-sig-get-linked-f5d6609.json` | `b8a1cbcbd203fa2f366aeb1883b66635dfa11ebcd8751d0caf2d130b510519b4` |
| INTEGER reader linked audit `integration/quic-der-int-get-linked-f5d6609.json` | `400d1338bc123f089a9dfed85551c50298ab6dbf414ed3b9a3c3c301236de5de` |
| Exact-image runtime log `integration/focused-images-f5d6609/quic_der_sig_get.log` | `bd5fc47c387b409fa8a86832292918e83a978ab145972af2eec11de671751450` |

The runner was linked from `f5d660911118ad21d8421337cc2a93d7bd4b1fe3`.
The INTEGER source overlay specializes only the linked entry and incoming
call address literals for that build. Distribution of these addresses
among the seven profiles is checked against the linked audit.

# Connection ID comparison development evidence

[`quic_cid_is`](../reference/tls.md#function-quic_cid_is) compares a byte span
with the payload of a 32-byte connection ID record. Its two length words are
little-endian u64 values. It returns status zero and writes the comparison to
an eight-byte output. A length mismatch or a length above 20 produces a zero
result without a payload read. Equal valid lengths compare every byte,
including both empty spans.

The [Lean reference](../../lean/Reference/QuicCidIs.lean) uses
[`Quic.BytesIs.reference`](../../lean/Reference/QuicBytesIs.lean) and the
[connection ID wire limit](../../lean/Reference/QuicCidPut.lean) from ETHLIB
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The
[reference theorem](../../lean/Proofs/QuicCidIsReference.lean) relates its
result to equality of valid lengths and pointwise byte equality.
The [baseline contract](../../lean/Expected/QuicCidIsBaseline.lean) instantiates
the obligations in asm-standard revision
`0db3e07f58a9ba89c5b6a46925b179de265ee7e8`.

## Registered targets

| ISA | Profiles | Expected statements | Proofs |
|---|---|---|---|
| ARM64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicCidIsARM64Baseline.lean) | [Proofs](../../lean/Proofs/QuicCidIsARM64Baseline.lean) |
| x86-64 | Linux, Windows, macOS | [Expected](../../lean/Expected/QuicCidIsX86_64Baseline.lean) | [Proofs](../../lean/Proofs/QuicCidIsX86_64Baseline.lean) |
| RV64GC | Linux | [Expected](../../lean/Expected/QuicCidIsRISCV64Baseline.lean) | [Proof](../../lean/Proofs/QuicCidIsRISCV64Baseline.lean) |

In `Quic.CidIs.ARM64` and `Quic.CidIs.X86_64`, the theorem names are
`linux_equal`, `windows_equal` and `macos_equal`. They match `LinuxEqual`,
`WindowsEqual` and `MacosEqual` in the corresponding namespace.
`Quic.CidIs.RISCV64.linux_equal` matches `Quic.CidIs.RISCV64.LinuxEqual`.

The proofs cover fetched execution through the caller's continuation, status,
reference result, exact output write, preservation of memory outside the
output, ABI preservation, data and code access bounds, leased regions and
termination. The matching-length branch establishes the entry state and
composes the fetched [`quic_equal` proof](quic-equal.md). The other branches
return directly. Public code locations, continuation, addresses and lengths
determine the architectural trace, including modeled fetch widths and data
accesses. Timing equality concerns costs over that trace. The caller controls
preparation and publication of the comparison result.

The model pins are x86lean `2a32a6ec0b5ddfe625f3720ac647082830390917`,
ARM64 `b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`, and sail-riscv-lean
`51c635c460125ac87955d061fcd902ce03b8011f` with lean-sail
`079463134b9c50450b8393e1566a09fc492a34d9`. The RV64GC model assumes stable
ordinary user-mode RAM translation and physical separation of the output from
protected bytes. The loader must preserve the audited executable regions and
the direct transfer under the common load slide. Hardware correspondence,
the loader, instruction-byte extraction and the Lean kernel remain trusted.

## Current CI binding

The [wrapper checker](../../tests/verification/check_comparison_wrappers.py)
extracts both entry addresses and the wrapper image from the reviewed Lean
definitions. It compares three calls from `quic_tp_read`,
their inherited return addresses and the next two instructions. It also
checks the wrapper instruction boundaries, the tail transfer and the file
mappings and fixups under the common slide. Replay requires the matching
`quic_equal` proof on the same executable and target. CI rejects a missing
callee or disagreement about the tail site, encoding or destination.

## Earlier aligned replay

The three `quic_tp_read` call sites copy the checked wire span to the aligned
varint scratch area. A length over 20 takes the transport parameter error
path. A zero length skips the copy. The caller clears 32 scratch bytes after
the comparison without disturbing the length or output. The registered
statement requires the first span to be aligned. The [common proof](../../lean/Proofs/QuicCidIsBaseline.lean)
establishes alignment for both tail arguments from the first span and the
eight-byte offset of the payload in the aligned ID record.

The seven baselines replayed against the linked runner manifest for `ea1925aa`
(SHA-256 `241fd1048f44dc1d386d147e3340f3999cd2dd11d9196dcbb31146d169767c33`).
The [scoped replay](../../tests/verification/replay_cid_is_scoped.py) used
the independent expected-source archive at `0c891d9b` (SHA-256
`e842f311e4b264ecb728b8a05725ad94964524b0beaac419f23ba920b7997965`).
It checked statement identity, axiom dependencies, fresh kernel replay
and the exact entry and callee bytes. The full runner and loop suites
passed on Linux on all three ISAs and on macOS ARM64.

| Replay in `cid-aligned-ea1925a/` | SHA-256 |
|---|---|
| `aligned1-reference.log` | `e302a76924a19d2dd1d14a9e88ca5e8b9c6120c387003cdcfefbfcc493eea1b5` |
| `aligned1-arm.log` | `000958f2926d841d9040dabc086cf9b0cd9473dc375fbe2303d6ac61c0df64cd` |
| `aligned1-rv.log` | `fd16ef82d8051e427c683e462317fe12c6c36fce47238b32bb92ea47b3c8a189` |
| `aligned2-x86.log` | `2316e9a8bc62d8e6db554722e1278cf99e44af1064d4bf3f2109113337e6f98d` |

## Earlier linked images

All seven runners were linked from assembly and caller revision
`39764f77edd4296da196297b65c9f9622a610006`. The static audit covers the four
incoming call sites per profile, their argument setup and result loads,
both internal guard branches, the direct tail transfer and its compared
callee image. The proof covers the callable entry through its return.

| ISA | Entry bytes | SHA-256 |
|---|---:|---|
| ARM64 | 52 | `aaea5774b2e061ba1f5f13aec58f104d7eae5b27ae10cbdc077af9a399a3ca46` |
| x86-64 | 35 | `1217507ff0cf9c77e2741cfc09b18e72fc40cc184ef7d0187aee9a9ad46b56cb` |
| RV64GC | 48 | `eaa48443568fc3ceef744f7053c04015b2d081fc140fc19588888fa2aea44601` |

The evidence paths are relative to the remote development verifier's
`~/asm-quic-fv-01a25fb2` directory.

| Evidence | SHA-256 |
|---|---|
| `trusted/artifacts-39764f7/runners.json` | `b82de165412d32a1a24115311e8b4c3d99a9f1e6806a22b2cb485bb29d526ce4` |
| `integration/quic-cid-is-linked-39764f7.json` | `81a9e67a314dfb70fcd534c408e345d8445dd8e71491433ba4a47a861dc4e565` |
| `trusted/cid-is-reference-1de8cfe/source.tar` | `155c28b62e440cb9cf37e2bff61bbfaad7fa024ac6a09b43a6504179573f8d65` |
| `trusted/cid-is-arm-equal-5d7d146/source.tar` | `820366a2da10cf0fb97b113a5dd25e9033e586e17dcd196158e9b9bb37bf6722` |
| `trusted/cid-is-x86-equal-b47523d/source.tar` | `9f861d9568fff461ceee84c9a7e0e3262ec85e8e8df04fa5ce90e75905c8495d` |
| `trusted/cid-is-rv-equal-b47523d/source.tar` | `0edf45af4f16b4efdef12af7b467025dd3fad7c68f7585800aa8d72a0dbcbc5e` |

The pinned ETHLIB `Base/Bytes.lean` has SHA-256
`2dfdb04016ba5e7516e3740e99ff9f2238c572e3df3896c851376bf35481984b`.
The Lean 4.29.1 compatibility copy has SHA-256
`56f4cb6b2cd7f5901af393bc15ea7ac13bb59a668ca7802beb9307522174a5ef`.
It replaces two rewrite lemma names with `dif_pos` and `dif_neg`.
The full pinned ETHLIB snapshot supplies the other reference dependencies.

## Independent verification

[The replay script](../../tests/verification/replay_cid_is_scoped.py) rebuilds
each sealed expected closure first, with Lean 4.29.1 and the pinned ISA model
caches. It then rebuilds the candidate sources from
`75e5057f784c9feebba33714b68ebb9e07e60300` into the same fresh search root and
checks the hashes of every sealed output again. `CheckScoped` verifies the
declaration providers, definitional equality with the sealed types and the
axiom closure. `leanchecker --fresh` checks the proofs in the kernel. The
replay reads both linked symbols and compares them byte for byte against
the corresponding model images.

From the verifier directory, `replay.py reference` selects the sealed
reference theorem and fixture. The `arm`, `x86` and `rv` arguments select
the three machine proof modules. Run the script with Python 3 after placing
the candidate Lean source tree in `src/`, `CheckScoped.lean` and
`QuicCidIsVectors.lean` alongside the script, and the pinned archives and
images under the sibling `trusted/` directory.

The reference theorem and all seven machine theorems passed the statement
and fresh kernel checks. The transitive axiom closure contains only
`propext`, `Quot.sound` and `Classical.choice`. All seven wrapper and callee
image pairs matched the linked bytes.

| Replay evidence | SHA-256 |
|---|---|
| `quic-cid-is-agent/final-reference.log` | `25302ab4d93f74c9bcbab43f1de86c7cd54697dd979383ad0c4d231e7e895ca6` |
| `quic-cid-is-agent/final-arm.log` | `4d5eb95c98ed43297ebadaee2ad9c6f61619e3652e5e2c56a03375a26be38d48` |
| `quic-cid-is-agent/final-x86.log` | `8dde59467cec1f5d9f8caef5f527fca10d12f5f0cecefce96bd12615249ad044` |
| `quic-cid-is-agent/final-rv.log` | `2497d503b862407605af4bc99f0c481c6ed939f1f563ba4239f1d33a016e103f` |

## Runtime vectors

The [direct fixture](../../tests/runner/cid_is_vectors.c) passed 156,800 cases
on each of Linux x86-64, Linux ARM64, Linux RV64GC and native macOS ARM64.
The same four profiles passed the full runner and loop suites. The
[Lean reference fixture](../../tests/runner/lean/QuicCidIsVectors.lean)
passed the same matrix. Both vary the two lengths over 0–25, 2⁶³ and 2⁶⁴−1,
the input alignment over eight offsets, and a changed byte over 25 positions.
The direct fixture checks status, the output word and sentinels around the
input and result. It passes a null span pointer on paths with no payload
reads. Windows x86-64, Windows ARM64 and macOS x86-64 have linked image
and kernel evidence.

| Runtime evidence | SHA-256 |
|---|---|
| `quic-cid-is-agent/focused-39764f7/linux-x86_64.log` | `de4a4cd4bcff227d38b89e1d2ec99cbc7097f0ba203d23340e8cf056679e3a63` |
| `quic-cid-is-agent/focused-39764f7/linux-arm64.log` | `e8c0443c30bc83780e07c7fbc93b454e77e557924171bffe88dad2c9565cb496` |
| `quic-cid-is-agent/focused-39764f7/linux-riscv64.log` | `22c8a06a8c3e860aa0e878b3eb55a653e43ecba6b1db340e4e89adbac84656dd` |
| `quic-cid-is-agent/focused-39764f7/macos-arm64.log` | `d766bd512b6756c601244c8278e97c417e85ba1343867f84c44474bc9656655a` |

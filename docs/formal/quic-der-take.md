# Tagged DER header verification

`quic_der_take` reads one DER header of the requested tag. It takes an
eight-byte-aligned backing buffer, an aligned u64 tag, an aligned pair
of u64 words for the byte count and cursor offset, and an aligned
24-byte result. The readable backing extent comes from the caller
and covers the complete span starting at the cursor. The cursor
can be at any byte offset. Status zero writes three little-endian words
for the tag, content start and exclusive content stop. Both offsets
are relative to the cursor. Status two preserves the result bytes
and reports a mismatched tag, malformed or truncated input, or a content
length above 65,535.
[Function contract](../reference/certificates.md#function-quic_der_take)

The reference adapts `EthLib.Serialization.Der.headerAt` at
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The adapter compares the
identifier against the full u64 expected tag and enforces QUIC's content
limit. The reference proof equates the adapter to independent canonical
length requirements and tag comparison.
[ETHLIB source](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Der.lean)
[Reference](../../lean/Reference/QuicDerTake.lean)
[Reference theorem](../../lean/Proofs/QuicDerTakeReference.lean)

| ISA | Registered theorems under `Quic.DerTake` | Expected type | Fetched execution |
| --- | --- | --- | --- |
| ARM64 | `ARM64.linux_aligned_equal`, `ARM64.macos_aligned_equal`, `ARM64.windows_aligned_equal` | [ARM64](../../lean/Expected/QuicDerTakeARM64Aligned.lean) | [Proof](../../lean/Proofs/QuicDerTakeARM64Aligned.lean) |
| x86-64 | `X86_64.linux_aligned_equal`, `X86_64.macos_aligned_equal`, `X86_64.windows_aligned_equal` | [x86-64](../../lean/Expected/QuicDerTakeX86_64Aligned.lean) | [Proof](../../lean/Proofs/QuicDerTakeX86_64Aligned.lean) |
| RV64GC | `RISCV64.linux_aligned_equal` | [RV64GC](../../lean/Expected/QuicDerTakeRISCV64Aligned.lean) | [Proof](../../lean/Proofs/QuicDerTakeRISCV64Aligned.lean) |

The entry proof fetches and executes the cursor-offset prefix and
composes it with the fetched tagged-header body. The public observation
contains the borrowed DER span and its bytes, expected tag, argument
addresses and return continuation. The x86-64 model uses flat memory
and the return stack word. ARM64 uses the pinned permission-aware
model. RV64GC uses Sail fetch and execution, stable mapped reads
and writes, a protected physical footprint and separation from
output synonyms. It permits scratch-register changes in x5–x7 and
x10–x17 alongside the instruction and next-instruction pointers.
The loader must establish image and continuation identity. The caller
must establish the register, extent, permissions, separation and
ownership conditions. Concurrent calls require disjoint writable outputs
and stable borrowed inputs. The execution models assume an uninterrupted
leaf call.

## Linked executables

The current runner has 14 calls from two certificate callers. The SPKI
classifier now checks its two fixed DER prefixes directly. The following
counts describe the archived build.

Assembly revision `a1b8ce41adce61eeb737ef0aa7c44b9460d1778a` has one
leaf per ISA. The four certificate callers contain 21 direct calls per
linked runner. They use the enclosing certificate backing buffer and
borrow its aligned window through the end of the DER span. Each call
uses a 64-byte slot in its caller's existing static frame to hold the
descriptor, tag, saved cursor and output pointer, and result. The
linked check verifies the argument setup, direct call bytes and targets,
and continuations. The proof scope begins at the leaf entry.

| Runner | Linked entry | Leaf bytes |
| --- | --- | ---: |
| linux-arm64 | `0x24a190` | 188 |
| linux-riscv64 | `0x4fe60` | 184 |
| linux-x86_64 | `0x239c80` | 180 |
| macos-arm64 | `0x10000b040` | 188 |
| macos-x86_64 | `0x10000b600` | 180 |
| windows-arm64 | `0x1400142f0` | 188 |
| windows-x86_64 | `0x140015ad0` | 180 |

The verifier trusts the pinned Lean kernel and ISA models, ELF/PE/Mach-O
extraction, the artifact manifest's pinned objdump, and the platform
mapping and loader assumptions in the expected modules. The RV64GC
check includes both halfwords of every fetched instruction through the
last return. The scoped replay rebuilds the independently sealed
semantic closure from source and checks candidate theorem types and
axioms, runs fresh kernel rechecking, and compares each complete modeled
image to the linked leaf. All seven profiles passed these checks.
[Linked executable checker](../../tests/verification/check_der_take_linked.py)
[Scoped replay](../../tests/verification/replay_der_take_scoped.sh)

## Vectors and receipts

The fixture exercises 67,456 cases per profile. It covers every initial
byte pair, then tests 20 boundary inputs at cursor offsets 0 through 31
with matching, mismatching and non-octet tags. Each invocation checks
output sentinels and the input descriptor and tag words. It passed on
Linux ARM64, Linux RV64GC, Linux x86-64, macOS ARM64 and each of the
seven isolated linked bodies. The Lean reference passed the mirrored
67,456 cases.
[C fixture](../../tests/runner/der-take/vectors.c)
[Lean fixture](../../tests/runner/lean/QuicDerTakeVectors.lean)

| Artifact | SHA-256 |
| --- | --- |
| `trusted/artifacts-a1b8ce4/runners.json` | `6764b319c3484296d0e396dd49add1ea23635f8d69583144976413ddfc7f4868` |
| `integration/quic-der-take-linked-a1b8ce4.json` | `73b1202b9561b8c6e49f672fd76e3d63813a3cec528a0ef0bf08fd41a1b1f1e3` |
| `trusted/der-take-reference-8fa7505/source.tar` | `6fd3c53ff5f40bd76d76c965aa50955e5329d1685b484662c155c7af14b15efb` |
| `trusted/der-take-aligned-arm64-a4ffe7c/source.tar` | `a77f33a873b02807505021269a8cee080ba7a9e9848aa93c512c0da682e7cc0e` |
| `trusted/der-take-aligned-x86_64-a4ffe7c/source.tar` | `c7f32ca86ac4ab4ec969c5b5f0da30a297ece3b5cb9a588acb739d24dad804df` |
| `trusted/der-take-aligned-riscv64-a4ffe7c/source.tar` | `9f243588c45b4d9619a5068d5bf21f0481a7e4b72597d1009e84d37f57bbdace` |
| `tests/runner/der-take/vectors.c` | `fcfe4ca36482cc90655a0c75b33019e88079d70b7c57c67957ca42a2f170f012` |
| `integration/focused-images-a1b8ce4/quic_der_take.log` | `925378fce14088b76f38c2c8199a6a2ebf742a19aff354f22a3eb7263ea9755a` |
| `trusted/der-next-reference-bbc4ced/source.tar` | `225a9adb91cf5c6fb46b8f7ee94bbfa9bef96548741105ddf289967aff7a2a57` |
| `quic-der-take-aligned-agent/linked.log` | `4f6ffc5e51553faab982f7eef16cf27e092ccd282c5837979566baab6ea6eb4f` |
| `quic-der-take-aligned-agent/reference-vectors.log` | `0e320b12168bbf6787ac1cdf9f4a82de433e95f49eed7b5b68631ec21eb32945` |
| `quic-der-take-aligned-agent/replay-arm64.log` | `487e40a179e075978f7c950283c927801dc7906dc3bb5d4ccf46c712ce7a30bf` |
| `quic-der-take-aligned-agent/replay-x86_64.log` | `cdf5604be8bb7a4e35819d9b763419f2075eaa03523f0f23fb775d3c91da8eb0` |
| `quic-der-take-aligned-agent/replay-riscv64.log` | `9c1567b651ee94eb5f28ced4abbad3bcf93a0dadf3f263240d04f28fa72e3825` |

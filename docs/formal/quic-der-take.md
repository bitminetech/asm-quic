# Tagged DER header verification

`quic_der_take` reads one DER header from a byte span. The expected tag and
accessible span length are independent little-endian u64 words. Status zero
publishes three little-endian words containing the tag, content start and
exclusive content stop. The offsets are relative to the first input byte.
Status two preserves every output byte. It covers a tag mismatch, malformed
encoding, a truncated span and a content length above 65,535.
[Function contract](../reference/certificates.md#function-quic_der_take)

The reference adapts `EthLib.Serialization.Der.headerAt` at
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. ETHLIB's `readTag` obtains
its value from the same header reader and filters the identifier octet.
The adapter retains relative header offsets and compares the identifier
against the full u64 expected tag. It also applies QUIC's content limit.
The reference proof establishes agreement with the independent canonical
length requirements and tag comparison.
[ETHLIB source](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Der.lean)
[Reference](../../lean/Reference/QuicDerTake.lean)
[Reference theorem](../../lean/Proofs/QuicDerTakeReference.lean)

| ISA | Registered theorems under `Quic.DerTake` | Expected type | Fetched execution |
| --- | --- | --- | --- |
| ARM64 | `ARM64.linux_equal`, `ARM64.macos_equal`, `ARM64.windows_equal` | [ARM64](../../lean/Expected/QuicDerTakeARM64Baseline.lean) | [Proof](../../lean/Proofs/QuicDerTakeARM64.lean) |
| x86-64 | `X86_64.linux_equal`, `X86_64.macos_equal`, `X86_64.windows_equal` | [x86-64](../../lean/Expected/QuicDerTakeX86_64Baseline.lean) | [Proof](../../lean/Proofs/QuicDerTakeX86_64.lean) |
| RV64GC | `RISCV64.linux_equal` | [RV64GC](../../lean/Expected/QuicDerTakeRISCV64Baseline.lean) | [Proof](../../lean/Proofs/QuicDerTakeRISCV64.lean) |

The machine boundaries use borrowed spans and the core ABI. The public
observation includes the DER input, tag, extent, addresses and return
continuation. The x86-64 model uses flat memory and the return stack word.
ARM64 uses the pinned permission-aware machine model. RV64GC uses Sail
instruction fetch, execution and RAM mapping. The RV64GC entry assumptions
require stable mapped reads and writes, a protected physical footprint and
separation from output synonyms. Each model assumes the recorded mapped
execution image and excludes asynchronous interruption of the leaf. The
loader must establish image and continuation identity, and the caller must
establish the register, extent, permission and ownership conditions at
entry. Concurrent calls require disjoint writable output regions and stable
borrowed inputs. Invocation timing and any disclosure of the result are
the caller's responsibility.

## Linked executables

Assembly revision `b7eb09b4e0ef9d8fa8f3c994ef1bfde3864125d5` has a single
leaf per ISA and no nested calls. The five certificate callers contain 22
direct calls per linked runner. They materialize the two scalar arguments
and a portable result in their own frames, then resolve the offsets after
success. The proof scope begins at the leaf's core entry. The linked check
also verifies the callers' argument setup, direct call bytes and targets,
and continuations.

| Runner | Linked entry | Leaf bytes |
| --- | --- | ---: |
| linux-arm64 | `0x24a670` | 180 |
| linux-riscv64 | `0x504e0` | 176 |
| linux-x86_64 | `0x23a200` | 176 |
| macos-arm64 | `0x10000b060` | 180 |
| macos-x86_64 | `0x10000b600` | 176 |
| windows-arm64 | `0x140014310` | 180 |
| windows-x86_64 | `0x140015ad0` | 176 |

The verifier trusts the pinned Lean kernel, ISA models, ELF/PE/Mach-O
extraction, and the platform mapping and loader assumptions in the expected
modules. The artifact manifest records the objdump binary by digest.
The scoped replay hashes the independently sealed semantic closure,
rebuilds it from source and checks the candidate theorem types and axioms.
Fresh replays passed all seven theorem type and axiom checks, kernel
rechecking for each ISA, and exact comparisons to the seven linked images.
[Linked executable checker](../../tests/verification/check_der_take_linked.py)
[Scoped replay](../../tests/verification/replay_der_take_scoped.sh)

## Vectors and receipts

The fixture exercises 66,016 calls per runnable profile. It covers every
initial byte pair, 20 boundary inputs, matching and mismatching tags,
non-octet tags, output sentinels and eight input alignments. The available
Linux ARM64, Linux RV64GC, Linux x86-64 and macOS ARM64 runs passed.
The executable checks cover all seven profiles.
[C fixture](../../tests/runner/der-take/vectors.c)
[Lean fixture](../../tests/runner/lean/QuicDerTakeVectors.lean)

| Artifact | SHA-256 |
| --- | --- |
| `trusted/artifacts-b7eb09b/runners.json` | `4ff0b047efdb4b8fb3d7608729b4ff88a43a399136c664da0997d2c8b2ac0d07` |
| `integration/quic-der-take-linked-b7eb09b.json` | `036cd236bc3ea9eda8c6975c09c4543e61410d8755d9e2170ab484af06c2e948` |
| `trusted/der-take-reference-8fa7505/source.tar` | `6fd3c53ff5f40bd76d76c965aa50955e5329d1685b484662c155c7af14b15efb` |
| `trusted/der-take-arm64-214f435/source.tar` | `9e742d59d5e8c5a698bef75816b8fe2df2bf626512fac1c8046c24982446cf9a` |
| `trusted/der-take-x86_64-214f435/source.tar` | `85f7903c0b50f60b19bd0ff56054337248ca7283fab7b7ce886e9a066bbbe0a5` |
| `trusted/der-take-riscv64-214f435/source.tar` | `28b70b0a4857d97a6a203d4943ce91e81f89795450a0b4ca0ea9f2769bd8e60f` |
| `tests/runner/der-take/vectors.c` | `8c179cb8bcc52a8ba337efcfbc2cc0de92a507e9a7495cbb40fdc61c65e35beb` |
| `quic-der-take-agent/focused-b7eb09b/macos-arm64.log` | `64b3c180a93a64f176fada91aaad11e314bf9d8139125f446e864d59d2a61109` |
| `quic-der-take-agent/quic-der-take-linked-check.log` | `4a5f0d48d15cc51815840154e69211b76237cb21f642404b963b4431cfe9cece` |
| `quic-der-take-agent/quic-der-take-reference-vectors.log` | `8f33a28097de5e87780fd02bacff8f22defb9c401b9b016e5ade1b6c38ab9c6f` |
| `quic-der-take-agent/focused-b7eb09b/linux-arm64.log` | `2dddfe859dda5e6a3820542fea12ffb9eeeb538f102c3871b148ba33ba7b7665` |
| `quic-der-take-agent/focused-b7eb09b/linux-riscv64.log` | `d5c4af3572413c13216a678fcbe1f9eed79b5bac870b8d770482518ac2e01c36` |
| `quic-der-take-agent/focused-b7eb09b/linux-x86_64.log` | `4dafb7ea9452d0653a4d22733c5d672d7105263dd37a49a1dfab581203eeebee` |
| `quic-der-take-agent/replay/arm64.log` | `1aef3df2bbf73625c9c181b27e2f4c0fabf777115873ba7edd3a89384cd88f1e` |
| `quic-der-take-agent/replay/x86_64.log` | `08d94159d707d5f7affea630b5cd3a208a4699b26805dcd3dbda72e20e6e0814` |
| `quic-der-take-agent/replay/riscv64.log` | `3546db0fb9ebbcfffdf24a7128bf16cd0392ee2ddaac7c6c3d184a93a5513116` |

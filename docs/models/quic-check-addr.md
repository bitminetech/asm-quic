# quic_check_addr fetched models

Validate a portable address family and UDP port on all three ISAs.

## Reference and execution

The portable Address layout stores the address family and UDP port as two little-endian u64 words. The reference accepts only families 4 and 6 and ports below 65536. The assembly reads both metadata words, stores one u64 validity word, and returns status 0. [Requirements](../reference/node.md#function-quic_check_addr) · [Lean reference](../../lean/Reference/QuicCheckAddr.lean)

The registered equality statements apply the shared baseline to fetched execution. They cover exact output bytes, the ABI return state, and the memory-access and retirement bounds. The fetch and access trace depends on the public addresses alone. The timing model assigns costs by instruction and access class under fixed public machine history. [Shared contract](../../lean/Expected/QuicCheckAddrContract.lean)

| ISA | Profiles | Instruction semantics | Expected statements | Theorems |
|---|---|---|---|---|
| x86-64 | Linux, macOS, Windows | [X86Lean](../../lean/Models/QuicCheckAddrX86_64.lean) | [Requirements](../../lean/Requirements/QuicCheckAddrX86_64Equal.lean) | [Proofs](../../lean/Proofs/QuicCheckAddrX86_64.lean) |
| ARM64 | Linux, macOS, Windows | [Trusted ISA semantics](../../lean/Models/QuicCheckAddrARM64.lean) | [Requirements](../../lean/Requirements/QuicCheckAddrARM64Equal.lean) | [Proofs](../../lean/Proofs/QuicCheckAddrARM64.lean) |
| RV64GC | Linux | [Sail RV64D](../../lean/Models/QuicCheckAddrRISCV64.lean) | [Requirements](../../lean/Requirements/QuicCheckAddrRISCV64Equal.lean) | [Proof](../../lean/Proofs/QuicCheckAddrRISCV64.lean) |

## Assumptions

- The loader supplies the audited image and caller continuation at the declared addresses. The caller supplies the core ABI entry state, keeps the input stable, and grants exclusive and disjoint access to the output.
- RV64GC uses stable Linux user mappings over ordinary RAM. The output is disjoint from the protected physical footprint, including any address synonyms.
- Built-image checks rely on the pinned linker, symbol extractor and disassembler for ELF, Mach-O, and PE, and the loader mapping recorded by the expected statements.

## Statement and kernel checks

The expected statements and their semantic dependencies came from candidate-free archives. The statement check compares each theorem's Lean type to its target-specific expected type and audits the theorem's transitive axioms. Kernel replay uses Lean 4.29.1.

| ISA | Expected source revision | Archive SHA-256 |
|---|---|---|
| x86-64 | `d2ef3da4554efcc8233a31aeecc321a906f3c752` | `747e2f83f40d3a5e7be5d5ae671ecc61c3775586e0037c587208d4d1baf4d1c9` |
| ARM64 | `e7477358c453a64dd4461606d7db7435be97ed48` | `abcd4c68020ceddcf277963ae614f3ae5725ba6b7d6b4ffc4e45ed6123b5b9f0` |
| RV64GC | `56cfde5dc2bd9aa76d5345ef53c7a342e9578365` | `2b5b646526482eefa24024575f00fbf9a5739a3fa2f1cba1d10ee6acee18101c` |

## Linked evidence

The seven-profile build uses assembly commit `1f723c0d756b9c303c9cb176fe5c6d270f071bd6`. The runner manifest SHA-256 is `ec7b1b9e2914359d04e9dc3ca1d0ef1c7364ab5870d0d0ecbfbc58a55c789532`. The linked image and caller audit SHA-256 is `33215cc5e5f11b9d48d557795295b25b053c403f7377f708973363b7748e1379`. The audit covers both DATAGRAM and DIAL calls and the reloads from their output buffers. [Lean image comparison](../../tests/runner/lean/CheckAddrImages.lean)

| ISA | Leaf instructions | Leaf bytes | Leaf image SHA-256 |
|---|---:|---:|---|
| x86-64 | 11 | 33 | `ee70df0150a48838b969c50a8b9b2eb5f924dd1939944d5f09150db16ac279dd` |
| ARM64 | 10 | 40 | `89d05ed6eed5304cb855bfc32e12ae1362c589850a7702a817a28a4141436292` |
| RV64GC | 10 | 40 | `8962e7ad08b35fb2a11cbbbba896c09aa9cacd0bcf84d9b3954d9c0c47c614dc` |

The Lean reference passes 13 metadata cases. The assembly runner tests each case with two IP payloads, verifies the complete input and both output sentinels, and checks status and validity. It passed on native Linux x86-64 and macOS ARM64 and under QEMU on Linux ARM64 and RV64GC. The current run provides static linked evidence for macOS x86-64 and both Windows profiles. [Lean reference vectors](../../tests/lean/QuicCheckAddrVectors.lean) · [Assembly vectors](../../tests/verification/quic_check_addr_vectors.c) · [Linux runner](../../tests/verification/check_addr_linux.sh)

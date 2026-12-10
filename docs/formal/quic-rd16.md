# `quic_rd16` development verification

The leaf reads a two-byte big-endian field when the independently supplied extent is at least two. Its reference applies ETHLIB `ByteOrder.ofBE` at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. A short input returns status 2 and leaves memory unchanged. The short path reads the extent word and, on x86-64, the return address.

| ISA | Theorem | Expected statement | Maximum instructions |
|---|---|---|---:|
| x86-64 | `Quic.Rd16.X86_64.quic_rd16.equal` | [Expected](../../lean/Requirements/QuicRd16X86_64.lean) | 9 |
| ARM64 | `Quic.Rd16.ARM64.quic_rd16.equal` | [Expected](../../lean/Requirements/QuicRd16ARM64.lean) | 9 |
| RISC-V | `Quic.Rd16.RISCV64.quic_rd16.equal` | [Expected](../../lean/Requirements/QuicRd16RISCV64.lean) | 10 |

The candidate-free source closure was sealed at `135576a` with SHA-256 `085f7cddb989a8dd1893531f7460e29ed0f2441e78d19bf6ce70ec54a99cf0e7`. The corresponding OLean archive has SHA-256 `e87fd7aaeafe2c4e0d9e038000e8f3416cd87cc1bddc03772494fc4f0de0f46f`. Fresh Lean 4.29.1 kernel replay with `--trust=0` passed the sealed expected-type comparison for all three theorems. Each axiom closure contains only `propext`, `Classical.choice` and `Quot.sound`.

The proofs establish the fetched instruction path, status, exact final memory, core ABI return, and data-access addresses and widths. The trace is determined by public code and argument addresses, the extent, and the return target and stack address where applicable. The two input bytes may be secret. The decoded 64-bit output is the permitted disclosure. The leaf uses a public extent comparison and fixed-width loads, shifts, OR and a store. Its architectural trace proof covers the modeled instructions and memory accesses. Physical instruction latency, cache behavior, speculation and scheduling remain platform obligations.

## Linked development builds

The seven runners were built at `025b37f73376e5a50ca0a5e454b13ffe33d8eb75`. The independently sealed manifest has SHA-256 `3b602b929383c32aff4ca7656e2525bc40e6069c7722c637752f6e57b8d2908b`.

| ISA | Profiles | Image bytes | SHA-256 |
|---|---|---:|---|
| x86-64 | Linux, macOS, Windows | 30 | `2a5ea0c8c0f2bc8c4f7b201799f13e1fa39f47384ed8a4905a533fea078a59cc` |
| ARM64 | Linux, macOS, Windows | 44 | `d2d400ecce206962445eb103b5aaeedfda57dc26abb80a47be7f1afab092e27d` |
| RISC-V | Linux | 30 | `bd8323ea0e72617af78966a760fb35ed5a0f725153fed72933fc7ecf280bb7ae` |

The [linked checker](../../tests/runner/check_rd24_linked.py) with `--reader quic_rd16` matched each reader to its independently sealed model image, checked the executable file mapping and excluded overlapping loader fixups. It compared every direct call's encoded target with the linked entry in each runner. The 33 sites are distributed across ServerHello (9), EncryptedExtensions (3), ALPN (1), signature algorithms (2), CertificateRequest (3), Certificate (1), CertificateVerify (2) and ClientHello (12).

The [focused Linux vector runner](../../tests/runner/rd16-linux.sh) passed natively on x86-64 and under QEMU on ARM64 and RISC-V. It tests all 65,536 field values at extents 0, 1, 2 and 8, with a null wire address at zero extent and guard words on both sides of the output. It also exercises the ALPN and signature-algorithm readers at all eight wire alignments with truncated and complete vectors. The existing focused `quic_rd8` and `quic_rd24` runners also passed against the changed TLS object on all three Linux ISAs. The full development runner passed on Linux for all three ISAs and on ARM64 macOS. macOS x86-64 and Windows on both ISAs have static evidence.

## Model and caller premises

- The proof starts at the leaf entry with aligned buffers, valid nonwrapping extents, permissions, disjoint output and core ABI state. Runtime loading must preserve the checked mapping and instruction bytes. The linked check uses the pinned LLVM disassembler, the file-format parsers and the sealed manifest and image digests.
- The x86-64 model uses the scoped decoder for the linked encodings and pinned instruction semantics. ARM64 uses the pinned decoder and executor. RISC-V uses pinned Sail fetch, decode and retirement with scoped execution of the used forms and compressed instructions expanded into the corresponding Sail base handlers. Ordinary Linux RAM grants and the protected translation footprint are entry premises.
- TLS callers bound the two byte copies by the remaining wire extent, then place the field, count and output in disjoint aligned stack slots. The x86-64 staging restores both incoming argument registers. ARM64 and RISC-V use the scratch argument registers clobbered by the old reader, preserving the live extension type carried by the caller. Each site keeps its existing alert or predicate result for short input, including the ServerHello version alert on its supported-version read.
- The leaf trace starts after frame setup and staging. Callers own public parsing shape, invocation timing and use of decoded lengths, IDs and algorithms, including parser branches and TLS alert disclosure. Proofs of the full TLS parsers, their integration and runtime target selection, and physical target timing remain separate obligations.
- Official CI coverage is tracked by the generated results tables.

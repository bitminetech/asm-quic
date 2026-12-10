# `quic_rd24` development verification

The leaf reads three big-endian wire bytes when its accessible extent is at least three. The independent reference delegates the byte interpretation to ETHLIB `ByteOrder.ofBE` at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. On shorter input the reference returns status 2, and the proof establishes that the leaf reads only the extent argument and leaves memory unchanged.

| ISA | Theorem | Expected statement | Maximum instructions |
|---|---|---|---|
| x86-64 | `Quic.Rd24.X86_64.quic_rd24.equal` | [`Quic.Rd24.X86_64.Expected`](../../lean/Requirements/QuicRd24X86_64.lean) | 12 |
| ARM64 | `Quic.Rd24.ARM64.quic_rd24.equal` | [`Quic.Rd24.ARM64.Expected`](../../lean/Requirements/QuicRd24ARM64.lean) | 12 |
| RISC-V | `Quic.Rd24.RISCV64.quic_rd24.equal` | [`Quic.Rd24.RISCV64.Expected`](../../lean/Requirements/QuicRd24RISCV64.lean) | 13 |

The expected definitions were sealed at `3635478`. The candidate-free expected modules compiled with Lean 4.29.1 and the pinned ISA and ETHLIB libraries. Their archive SHA-256 is `2b5c01d4011a50c19e3b589117da8254a018542e716c32db5fc1ffef62f36268`. The proofs passed fresh kernel replay and comparison against those expected statements. Each axiom audit found only `propext`, `Classical.choice` and `Quot.sound`. The three proofs establish the fetched instruction path, return status, entire final memory, normal ABI return and exact sequence of data addresses and widths. The trace depends on the public code and argument addresses, extent and, on x86-64, stack address. The ABI return uses the caller's public return target. Callers are responsible for keeping invocation timing and use of the output consistent with their disclosure policy.

## Linked development builds

Seven linked development runners built from `31fa7bfb959016406b6dd6fac441ea9057e8f830` were joined to the independent manifest with SHA-256 `dd194a4fa5d296a4ba23c63c78aa5ef9aa7251874608521d8924c560690b14a1`. Their reader bytes match the independently extracted images:

| ISA | Profiles | Image bytes | SHA-256 |
|---|---|---:|---|
| x86-64 | Linux, macOS, Windows | 39 | `50b42837b2199215d81dcc6ef34fe93fbd92ed07351ccd94f1874304270cce03` |
| ARM64 | Linux, macOS, Windows | 56 | `7817d37e12abdab88344eae257d43e8592f6f35ebc76bfe424669cd6d96a20cc` |
| RISC-V | Linux | 38 | `7de408f6f20e9671c6b2b0418f0fc8022a606591f9620e353e3f9f525c011679` |

The [linked check](../../tests/runner/check_rd24_linked.py) verified both direct certificate-parser calls target the matching reader entry in each runner. It also checked each reader's file-backed executable mapping and excluded overlapping loader fixups. The checker relies on the pinned LLVM disassembler, the linked-format parsers and external manifest and image pins.

The [focused development vectors](../../tests/runner/rd24_linux.c) passed using the x86-64 Linux object natively and the ARM64 and RISC-V Linux objects under QEMU. These vectors include zero-, one- and two-byte extents and the complete three-byte field. They exercise the certificate parser at each possible offset modulo eight, including both truncated fields and an input that reaches the extension checks after both reads succeed.

The standard development runner passed its vector suite for all three Linux runners and the ARM64 macOS runner. The x86-64 macOS and Windows runners were available for static checks. Runtime execution on the development hosts requires Rosetta or a Windows execution environment for those runners.

## Model and caller premises

- The leaf proof starts at the verified core entry with the declared aligned buffers, nonwrapping extents, memory permissions and ABI state. It assumes the running loader preserves the artifact mapping and loaded instruction bytes.
- The x86-64 proof uses the scoped byte decoder and the pinned x86 execution model. The ARM64 proof uses the pinned decoder and executor.
- The RISC-V proof uses the pinned Sail decoder, fetch and retirement with scoped execution of the used instruction forms. Its compressed forms use the standard expansions to Sail base-instruction handlers. The ordinary Linux RAM grants and protected translation footprint are explicit platform premises.
- The two caller adaptors are covered by linked call-target checks and Linux development vectors. The fetched proofs cover the reader leaf. Certificate processing beyond the bounded reads has its own obligations.
- Runtime loader behavior and physical timing require separate evidence. The generated results tables record official CI coverage.

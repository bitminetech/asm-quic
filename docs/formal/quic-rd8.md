# `quic_rd8` development verification

The leaf reads one byte when its accessible extent is nonzero. The reference applies ETHLIB `ByteOrder.ofBE` at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` to the single byte. With zero extent, the reader returns status 2 and reads only the extent word and, on x86-64, the return address. Its memory is unchanged.

| ISA | Theorem | Expected statement | Maximum instructions |
|---|---|---|---|
| x86-64 | `Quic.Rd8.X86_64.quic_rd8.equal` | [Expected](../../lean/Requirements/QuicRd8X86_64.lean) | 6 |
| ARM64 | `Quic.Rd8.ARM64.quic_rd8.equal` | [Expected](../../lean/Requirements/QuicRd8ARM64.lean) | 7 |
| RISC-V | `Quic.Rd8.RISCV64.quic_rd8.equal` | [Expected](../../lean/Requirements/QuicRd8RISCV64.lean) | 7 |

The candidate-free expected source was sealed at `ee258ec` with SHA-256 `5f84c2dc06c41004a6f804b00750fffc81ff876b65c22d43bb7aa304afd17360`. The expected OLean archive compiled from it with Lean 4.29.1 and the pinned ISA and ETHLIB libraries has SHA-256 `5156ef22c6994847ae40fb3f844f7b9c12f0cef66fd108c3a54ec542cd19daa9`. Fresh kernel replay with `--trust=0` and comparison against the sealed expected types passed for each theorem. The axiom closures contain only `propext`, `Classical.choice` and `Quot.sound`. The proofs establish the fetched instruction path, returned status, exact final memory, core ABI return and data-access addresses and widths. The local trace uses the public code and argument addresses, extent, return target and, on x86-64, stack address.

## Linked development builds

The seven runners were built from `d82c2496bc0617ec6c09b833a76f3356d2217ec4`. The independently sealed manifest has SHA-256 `0086e5b25b07fd29f15d85f7bbc9d9ae76aa9b87e396cc3650ec8b2afe5394c1`.

| ISA | Profiles | Image bytes | SHA-256 |
|---|---|---:|---|
| x86-64 | Linux, macOS, Windows | 21 | `0d4f40f18730ef8d3490a6a9c20e78a16372f39d2ac40cc14bc92d5edea0d999` |
| ARM64 | Linux, macOS, Windows | 36 | `3faf56453992ca82dcd96c90c9ca998f075080d9cb4de350bf7aa1f58b1125a2` |
| RISC-V | Linux | 22 | `4e1338ac54ef48991f1b45492c20847842fb47d670cadf1c76c7a318814d5603` |

The [linked checker](../../tests/runner/check_rd24_linked.py), run with `--reader quic_rd8`, matched each reader to the independent image, checked its executable file mapping and excluded overlapping loader fixups. It verified all nine direct call sites across the ServerHello, ALPN, CertificateRequest, Certificate and ClientHello parsers in each runner. The expected model images also matched the independently sealed linked bytes. The check depends on the pinned LLVM disassembler, linked-format parsers and external manifest and image digests.

The [focused Linux vector runner](../../tests/runner/rd8-linux.sh) passed natively on x86-64 and under QEMU on ARM64 and RISC-V. It checks every byte value, a null wire address at zero extent, unchanged short-path output, the two output guard words and all nine parser call sites at each wire alignment modulo eight. The standard development runner passed on the three Linux ISAs and on ARM64 macOS. The x86-64 macOS and Windows runners passed the static checks. The development hosts lacked a runtime for those three runners.

## Model and caller premises

- The leaf proof starts at the core entry with the documented aligned buffers, nonwrapping extents, permissions and ABI state. It assumes the runtime loader preserves the artifact mapping and instruction bytes.
- The x86-64 proof uses a scoped byte decoder and the pinned x86 execution model. The ARM64 proof uses the pinned decoder and executor.
- The RISC-V proof uses pinned Sail fetch, decode and retirement with scoped execution of the instruction forms used here. The compressed instructions expand into Sail base handlers. The ordinary Linux RAM grants and protected translation footprint are explicit platform premises.
- Parser frame setup and bounds checks precede each modeled call. The caller owns the wire range and extent, the aligned staging, invocation timing and use of the returned byte. Parser behavior beyond the reader, runtime loader behavior and physical timing have separate obligations.
- Official CI coverage is tracked by the generated results tables.

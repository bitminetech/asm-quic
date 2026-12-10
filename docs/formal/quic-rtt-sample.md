# quic_rtt_sample verification

The private helper accepts an aligned connection record and pointers to three
eight-byte inputs. It stores the raw sample, initializes the estimator when the
sentinel is present, and otherwise updates the minimum before applying the
ACK-delay gate. The caller supplies zero ACK delay outside Application Data.
Variance uses the old smoothed RTT. The means preserve their single final
integer rounding across the full unsigned 64-bit range.

The [independent Lean transition](../../lean/Reference/QuicRTTSample.lean)
uses unbounded arithmetic and follows [RFC 9002 §§5.2–5.3](https://www.rfc-editor.org/rfc/rfc9002.html#section-5.2),
[Appendix A.7](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.7), and
[verified erratum 7539](https://www.rfc-editor.org/errata/eid7539).

## Lean replay

The three proofs establish the expected fetched trace, reference memory,
return status, architecture-specific register preservation, and termination
bound under their entry premises. They cover initialization and repeated
samples, including both sides of the ACK-delay eligibility gate.

| ISA | Theorem | Image bytes | SHA-256 of independently sealed image |
| --- | --- | ---: | --- |
| x86-64 | `Quic.RTTSample.X86_64.equal` | 239 | `af68ae75a92d40bb363207101a48d5c05b115d30e3178c527592541120ced44b` |
| ARM64 | `Quic.RTTSample.ARM64.equal` | 188 | `6ca1204cf5f3ae6098fd9268af53547bd724112b0fee21e3e4d1b041385cd388` |
| RISC-V | `Quic.RTTSample.RISCV64.equal` | 182 | `729dc77f1c292242559e8dd49e86873bd00f751c6a1b41fb48829c3eacd6ec12` |

Lean 4.29.1 checked each theorem in a fresh replay with externally sealed,
candidate-free expected modules. All three reported only `propext`,
`Classical.choice`, and `Quot.sound`. The candidate-free source archive for
`8dca875` has SHA-256
`24dc470eac35881b7906663704a312f33e3fc5997096f8eb4c023ce9e6ccf84e`.
Its expected-only OLean archive has SHA-256
`3e972288dbcf2e934ff4cfd47f5fb75473461455834fae4bfafa83df9e1c9c2c`.

RISC-V replay uses the pinned Sail decoder and base instruction handlers.
The proof checks decoding at every instruction start and uses the standard
base expansions for compressed instructions. Execution assumes the ordinary
RAM and mapping conditions in the requirements. The scope excludes full
upstream dispatcher correspondence, runtime loader and instruction-cache
state, external wrappers, full `quic_on_ack` execution, and microarchitectural timing.

## Seven linked development runners

The runners were sealed from source `5581d84187a6105ebd5916f4dd79839de115dd85`
with dependency `6df4597fa0c3584d5eef4f89cbc647797316853d`.
The runner manifest SHA-256 is
`257845f773af51d4fb4306a0e18a3f5fcb2098ace10520f665af6a1d7e268a23`.
The [linked checker](../../tests/verification/check_linked_leaf.py) verified
manifest and artifact identity, the sealed bytes in the file-backed executable
mapping, and absence of a relocation overlapping the helper. With
`--caller quic_on_ack` it decoded the displacement from the linked call
instruction itself and checked that the computed target is the helper entry
and the sole direct call site found by the manifest-pinned disassembler.

| Linked profile | Helper entry | Call instruction in `quic_on_ack` |
| --- | --- | --- |
| Linux x86-64 | `0x23e670` | `0x23e62a` |
| Linux ARM64 | `0x24e710` | `0x24e6bc` |
| Linux RISC-V | `0x53a10` | `0x539be` |
| macOS x86-64 | `0x10000fd00` | `0x10000fcba` |
| macOS ARM64 | `0x10000f430` | `0x10000f3dc` |
| Windows x86-64 | `0x140019ff0` | `0x140019faa` |
| Windows ARM64 | `0x140018320` | `0x1400182cc` |

The static checks use linked file addresses. Mach-O relocation inspection
uses the manifest-pinned LLVM objdump dyld tables. Linux x86-64 ran natively
and Linux ARM64 and RISC-V ran under QEMU. Each passed the complete runner
and the direct RTT suite of 13 boundary cases and 4,096 deterministic random
cases. The macOS and Windows results cover static development artifacts.

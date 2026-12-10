# Packet number decoding

The [Lean reference](../../lean/Reference/QuicPNDecode.lean) extracts
`PacketNumberLength`, `numberLength`, and `decodePacketNumber` from the pinned
EthLib packet module at commit `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` and
extracts its `Error` type from the pinned wire module. Their respective source
SHA-256 hashes are
`6a3b8e9a3868ff314d321b4895f2efe5b944395c6280d315d476e5c8c71380ac` and
`299ad2a2aee0ee145c35b41988e06b537febbf59856eb29616a769c5fd011a17`.
The wire module's dependencies reach `EthLib.Base.Bytes`, which uses
`dite_eq_left` and `dite_eq_right`, unavailable in Lean 4.29.1.
[EthLib packet source](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Packet.lean).
[EthLib wire source](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Wire.lean).

`wordDecode_correct` proves the shared 64-bit arithmetic equivalent to the
pinned source with the ABI's status mapping. The checked arithmetic handles
all four valid widths, zero expected number for NONE, both half-window
comparisons and rejected candidates at or above the packet number limit.
When the expected number is 2^62, the lower-window adjustment can still
produce a valid packet number.

## Fixed-schedule implementation

The active decoder at assembly commit `171f165` treats all three packet
number words as confidential. It always reads each aligned input once,
writes one aligned result word and returns once. It writes zero on either
error status. The output used by `quic_open` is a private stack slot, and
the caller still returns before changing the packet, work area or result
bytes on decoder failure. The three linked instruction schedules consist
of fixed-address loads, register arithmetic and conditional selections,
a fixed-address store and return. Target timing and the enclosing
`quic_open` path through authentication still require analysis.

The seven independently built runner profiles are recorded in manifest
`e13ec57e18600dc7b17572da22dbbd843b9ad65204d078a28ad3a277e478b21f`
(SHA-256). The function slices came from the linked executable segments.

| ISA | Linked profiles | Bytes | Image SHA-256 |
| --- | --- | ---: | --- |
| ARM64 | Linux, macOS, Windows | 176 | `6356f18ad1fe182bb7cb4817ee70ddda9a3b876ea8f62e71c4aec6b4026cdbf9` |
| x86-64 | Linux, macOS, Windows | 182 | `a07968ddd9852e47e88a93a024522c7c9f42a43aa915786cb6ff492e840d97bf` |
| RISC-V | Linux | 182 | `95357a1ebba1c73353e1d08cbf58e28fd1d8c6622d9c069b6b14a944811a8e10` |

The focused development harness passed 326,872 decoder calls and eight
`quic_open` failure cases per ISA on fresh Linux objects, natively on
x86-64 and under QEMU on ARM64 and RISC-V. It now checks zero on failure
as well as status, reconstructed values, input preservation, output
guards, and preservation of the caller’s packet, work area and result.

## ARM64 fetched trace

The ARM64 trace proof fetches and evaluates all 44 instructions in the 176-byte linked image.
For every entry satisfying the alignment, permission and buffer-separation
premises, it proves the exact sequence of instruction addresses and exactly
three reads and one write at the supplied addresses. The execution returns
to the original link register with running status. Two executions with
matching public addresses have the same trace when all three input words
and previous output bytes differ. The theorem depends on `propext`,
`Classical.choice` and `Quot.sound`.
[Proof source](../../lean/Proofs/QuicPNDecodeARM64Fixed.lean).

The frozen ARM64 expected type also requires the returned status and stored result to match the reference.
That equivalence remains open for the fixed-schedule image. While the
earlier ARM64 proof at `92b1288` covered those values for the linked
`e4182e5` image, its trace treated the input words as public. The other
ISAs' full fetched-execution proofs and the official Section 8 gates
also remain open.
[Frozen expected type](../../lean/Expected/QuicPNDecodeARM64Fixed.lean).

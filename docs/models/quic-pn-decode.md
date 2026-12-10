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

## ARM64 fetched execution

`Quic.PNDecode.ARM64Fixed.equal` fetches and evaluates all 44 instructions
in the 176-byte linked image. For every entry meeting the alignment,
permission and buffer-separation premises, it proves the exact instruction
sequence and exactly three reads and one write at the supplied addresses.
The returned status and written word agree with the pinned EthLib mapping,
including a zero output on both failure statuses. The execution preserves
the supplied stack pointer, the nonvolatile registers and ambient state,
and returns to the original link register. Two executions with matching
public addresses have the same trace when all three input words and
previous output bytes differ.
[Proof source](../../lean/Proofs/QuicPNDecodeARM64Fixed.lean).

Candidate commit `58ca17d` passed a fresh Lean 4.29.1 replay assigning
`equal` to the independently frozen expected type. The source archive
SHA-256 is
`711470224f99f11af085e8cea89a468efd0acd5fad9c3622d084d90df10d9d16`.
The expected-only OLean archive SHA-256 is
`07810e292681e7942cc303162ac3ef24ed3b7799714a1fd9c6fa505c5002eabc`.
The replay log SHA-256 is
`4836752d0fb888c30079b4323e5b7689029d475d524a26387acc09e527ab4866`.
The assignment depends on `propext`, `Classical.choice` and `Quot.sound`.
[Frozen expected type](../../lean/Expected/QuicPNDecodeARM64Fixed.lean).

## x86-64 fetched execution

`Quic.PNDecode.X86_64Fixed.equal` fetches and evaluates all 55 instructions
in the 182-byte linked image. It proves the same trace for different
confidential input words with matching public addresses. The trace
includes three input loads, one output store and the stack access on
return. The returned status and written word agree with the pinned
EthLib mapping, including zero on error. The return PC, stack adjustment
and preservation of registers and ambient state agree with the ABI.
[Proof source](../../lean/Proofs/QuicPNDecodeX86_64Fixed.lean).

Candidate commit `d95cce0` passed a fresh Lean 4.29.1 replay assigning
`equal` to the independently frozen expected type. The source archive
SHA-256 is
`5aa74f72997d885319c83f2d132d3276b1b48041f53edfa2f0f868f13a249d30`.
The expected-only OLean archive SHA-256 is
`9c69a0c25886437a866323a6431e8dd45b1a3482e04a61741692b6d70846493e`.
The replay log SHA-256 is
`4836752d0fb888c30079b4323e5b7689029d475d524a26387acc09e527ab4866`.
The assignment depends on `propext`, `Classical.choice` and `Quot.sound`.
[Frozen expected type](../../lean/Expected/QuicPNDecodeX86_64Fixed.lean).

## RISC-V fetched execution

`Quic.PNDecode.RISCV64Fixed.equal` proves that the actual Sail fetch,
decode and execution of all 51 instructions in the 182-byte linked image
return the pinned EthLib status and result word. It verifies the reached
compressed-instruction expansions against Sail's generated handlers.
The proof transports ordinary RAM and translation grants across the
leaf’s register and memory writes. It proves that execution preserves
the stack pointer, nonvolatile registers and memory outside the eight-byte
output word. It returns through the original link register. With matching
public addresses, different input words have the same instruction and
memory-access trace.
[Proof source](../../lean/Proofs/QuicPNDecodeRISCV64ALU.lean).

Candidate commit `7faedf6` passed a fresh Lean 4.29.1 replay assigning
`equal` to the independently frozen expected type. The source archive
SHA-256 is
`a60782942ad9774404ca0a49446d5b97ae6b54df9873f4a41b283b561e951ca7`.
The expected-only OLean archive SHA-256 is
`2790b8c228c8ef1538fe2061c7660b56e4342c2399ccc116aba6798ef8008d66`.
The replay log SHA-256 is
`4836752d0fb888c30079b4323e5b7689029d475d524a26387acc09e527ab4866`.
The assignment depends on `propext`, `Classical.choice` and `Quot.sound`.
[Frozen expected type](../../lean/Expected/QuicPNDecodeRISCV64Fixed.lean).

## Linked development runner checks

The seven manifest-bound runners contain the sealed decoder images in
executable, file-backed code. Each linked `quic_open` has one direct
call to its decoder. The check identified the call boundary in
disassembly, mapped both the call and decoder back to the executable
file, and independently decoded the call displacement from the raw
bytes. ELF relocations, Mach-O dyld bind and rebase entries, and PE base
relocations and import-address tables leave those bytes intact. The linked
check log SHA-256 is
`9ad527b561bec6a6dbae2a3294bef7cfa27bca486920335c53f6cfb0e2b61646`.

The linked checks establish static target identity for these development
runners. Runtime loader behavior, the caller's proof obligations at the
call site, and the confidentiality and timing of the entire authenticated
receive path remain open. The Linux rollback harness exercises the caller
failure branch while the formal proofs apply to the decoder leaf.

The earlier ARM64 proof at `92b1288` covers the superseded `e4182e5` image
with the three input words treated as public. The [registered baseline evidence](../formal/quic-pn-decode.md) records
all seven current development profiles and the remaining Section 8 gates.

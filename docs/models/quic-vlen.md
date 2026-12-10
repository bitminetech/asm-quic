# `quic_vlen` developer evidence and boundaries

The leaf borrows an aligned eight-byte input and a separate aligned eight-byte
output. For an input below 2^62, it writes the shortest QUIC varint width as a
little-endian word and returns status zero. The output is independent of the
prior output bytes. The reference computes
`1 + tailLength (minWidth v)` using the unchanged definitions from ETHLIB
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.

See the [registered development baseline](../formal/quic-vlen.md) for the
latest seven-profile binding. This page records the earlier scoped checks.

## Scoped Lean checks

Each `equal` passed developer replay with Lean 4.29.1 in a fresh directory
against its independently frozen expected-only closure and the pinned
imports. A separate import checked each theorem against its `EqualExpected`
type and reported only `propext`, `Classical.choice`, and `Quot.sound`.

| ISA | Theorem | Widths 1, 2, 4, 8 in modeled instructions | Developer proof commit |
| --- | --- | --- | --- |
| x86-64 | [`Quic.Vlen.X86_64.equal`](../../lean/Proofs/QuicVlenX86_64.lean) | 7, 10, 13, 14 | `06d8fc5` |
| ARM64 | [`Quic.Vlen.ARM64.equal`](../../lean/Proofs/QuicVlenARM64.lean) | 8, 11, 13, 14 | `cdcd7ac` |
| RISC-V | [`Quic.Vlen.RISCV64.equal`](../../lean/Proofs/QuicVlenRISCV64.lean) | 8, 10, 11, 12 | `9965ba2` |

The x86 byte check relates the fixed-image decoder to the instruction table.
The x86 theorem replays all four paths through x86lean's program-indexed execution.
The caller supplies valid data and return-slot regions, an aligned stack,
separation from the output, and canonical branch and return targets. The
environment establishes permissions and code identity for the total-memory
model.

ARM64 fetches and decodes executable words at the actual PC. The caller and
loader supply aligned data, stack and return addresses, sufficient readable
and writable extents, and an executable image disjoint from the output. The
store preserves that image through the remaining status and return fetches.

RISC-V uses the pinned Sail RV64GC fetch, decoders, and generated integer
handlers. The user-mode profile disables landing-pad checks. Its ordinary-RAM
boundary supplies stable scoped translation and access grants and a protected
physical footprint covering the code, input and translation structures.
The physical output is disjoint from that footprint. The fetch grant also
accounts for the upper half of the final compressed instruction's fetch
granule when the platform fetches an aligned word. The local dispatcher
accepts the exact reachable scalar instruction forms. Correspondence to the
whole-ISA dispatcher and operating-system execution loop remains outside the
claim.

The architectural observation relation treats the code base, call addresses
and result width as public. The proofs relate the four execution traces and
the access addresses under this policy. Width is disclosed by the branch path,
retired instruction count and output. The caller owns any confidentiality
requirements for preparing, scheduling and using the call. Physical timing,
speculation, caches and concurrent execution require separate correspondence
and environment assumptions. The leaf does no allocation, external operation,
resource transfer or pending work.

## Frozen development inputs

| ISA | External freeze | Source archive SHA-256 | Expected-only olean archive SHA-256 |
| --- | --- | --- | --- |
| x86-64 | `vlen-x86-1543df2` | `58b91f2d7351442b477788732d323324c4162e5fd3853b461e63beb7389ef798` | `593c60704b884473abe29e2a3971958486facb513a77bcb0bcb57e8261808afb` |
| ARM64 | `vlen-arm64-01f3d96` | `ca2a7e16ebe31e6a67b610d7c150e31ee932e2436d38e52fabad9ef7b5d519a9` | `3bab69d238faa69bcae30aa0eae92a04ff17a9b91acc2a97fc2cab6ba71631a3` |
| RISC-V | `vlen-riscv64-9bda7d8` | `f17d5339fbc68c269f0151989a7b9b7e3b557b13dc00240b4ebd20c6c655ea63` | `7c4b8c12d8e82c09993a4e34969e0b0eea11e7eec66c2485cf5777b11d2a2672` |

## Developer artifacts and runtime checks

The seven linked runner profiles for source
`24ad02096508a582824c6adaa5b5039de768913a` passed
[`check_linked_leaf.py`](../../tests/verification/check_linked_leaf.py) against
the exact local symbol, the extracted image and the external runner manifest.
The profiles are x86-64 and ARM64 on Linux, macOS and Windows, and RISC-V
on Linux. The manifest SHA-256 is
`9fd7e23bef0e339d35de82de4698bf1e12fc644555f62797ad6f7c0f04478bf3`.
The checked model images reproduce these digests.

| ISA | Size | Image SHA-256 |
| --- | ---: | --- |
| x86-64 | 53 bytes | `5e34c3d38e2e56ad8420e1f9f0e3979615d63c7c4506ad8b30d5fa708fec9dec` |
| ARM64 | 76 bytes | `2a91f02f9f749499465b6199feff1a5d51400386a4d88b2ac32bb1dd0f61087d` |
| RISC-V | 48 bytes | `d6502ee0914348f7ed16e4b34f2f7c800057742e35d448ab03f7796c7690615a` |

The three Linux ISA objects passed width-boundary, status and input-preservation
checks from zero through 2^62−1. ARM64 and RISC-V ran under QEMU. All three
Linux runners passed 1,843 vector cases and 12 integrated scenarios with
matching scenario digests and packet counts. The shell loops passed both
echo/close rounds. These executions provide developer evidence for caller
integration.

## Section 8 items pending

Official CI replay, axiom and dependency validation, and release-artifact
binding are pending.
The static checker relies on its ELF/PE readers and pinned LLVM tooling for
Mach-O. The runtime loader must establish image identity, permissions and
relocation correspondence. Checked callers and native adapters must establish
entry preconditions, including actual resource ownership, at each linked call
site. The developer vector and shell runs cover sampled caller behavior.

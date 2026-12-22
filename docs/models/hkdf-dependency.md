# HMAC-SHA-256 and HKDF dependencies

QUIC pins asm-crypto at `6df4597fa0c3584d5eef4f89cbc647797316853d`.
The HMAC and HKDF proofs under the three `AsmCrypto` directories in
`lean/` come from asm-crypto `48d87ee24737ff9be63b0baa0d77f27c10df8306`.
Both revisions have identical `hmac.s` and `sha256.s` files on all three
architectures. This matters for the short-key path on ARM64 and RISC-V,
where the pinned key helper leaves the return register unspecified.
The HMAC proof uses the resulting key block. The public HMAC entry
sets its own status.

The [SHA-256 dependency](sha256-dependency.md) describes the common ABI,
memory models, licenses and EthLib revision. The port uses that same
`CryptoEth` namespace and shares the existing SHA-256 proofs. The
HMAC and HKDF source uses the [asm-crypto license](../../lean/Models/AsmCrypto/LICENSE).
The additional EthLib modules use [CC0](../../lean/Models/AsmCrypto/EthLib/LICENSE).

## Linked images

The [image checker](../../tests/verification/check_hkdf_dependency.py) reads
the six images and signed offsets directly from Lean. Its per-ISA digest
includes each offset and byte length as 64-bit little-endian integers
followed by the bytes. Each row below is relative to `crypto_hmac_sha256`.
SHA-256 includes the padding and constants following its instructions.

| Symbol | x86-64 | ARM64 | RISC-V |
| --- | ---: | ---: | ---: |
| crypto_sha256 | −1200 | −896 | −1344 |
| crypto_hmac_sha256 | 0 | 0 | 0 |
| crypto_hmac_key | 768 | 848 | 816 |
| crypto_hmac_finish | 864 | 992 | 992 |
| crypto_hkdf_extract | 272 | 304 | 304 |
| crypto_hkdf_expand | 288 | 336 | 320 |

The QUIC runner places SHA-256 immediately before HMAC. The port updates
the three call displacements in the HMAC helpers and checks the resulting
instruction decodes, destinations and saved return addresses. The checker
requires unique symbol addresses, executable sections and loader mappings
that preserve the bytes on every supported target.

## Proof boundary

`Crypto.HKDFSHA256.<ISA>.extract_serial` derives the execution,
output and frame from the entry conditions at the linked Extract symbol.
The HMAC trace theorems compare two secret inputs with equal public
lengths, offsets, pointer layout and capacity. The RISC-V instruction
certificates cover successful decodes at every accepted halfword offset
in the five routines as well as the SHA-256 image. The Expand check
uses eight ranges of 64 offsets to bound kernel memory consumption.

The caller must establish the entry conditions and connect each trace
to its platform. For Linux RISC-V this includes proving that the Sail
machine retires each instruction with ordinary RAM. The Expand image
and its decoder checks alone do not establish its functional result.

## Expand execution

The HKDF-Expand files under [the imported proofs](../../lean/Proofs/AsmCrypto/HKDFSHA256)
use the same asm-crypto revision and six linked images as Extract. The port
keeps the serial execution, memory and public-trace arguments. QUIC supplies
the caller, ABI and platform conditions. The upstream scheduling and
top-level registration layers are outside this dependency.

The paired execution proofs return both output postconditions together
with a shared trace and an instruction bound. They account for the actual
number of digest blocks, including the empty result. The bound consists
of setup, one per-block allowance for each iteration, and the final return.
The x86-64, ARM64 and RISC-V proofs use their respective decoded loops.

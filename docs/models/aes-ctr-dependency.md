# AES-128-CTR dependency for header protection

The QUIC build uses asm-crypto `6df4597fa0c3584d5eef4f89cbc647797316853d`.
The AES execution proofs and their transitive imports come from asm-crypto
`48d87ee24737ff9be63b0baa0d77f27c10df8306`. The port shares the
[existing ISA models and EthLib namespace](sha256-dependency.md).
It preserves the [asm-crypto license](../../lean/Models/AsmCrypto/LICENSE)
and [EthLib license](../../lean/Models/AsmCrypto/EthLib/LICENSE).
The finite case analyses and function updates use local Lean definitions.
The x86 register and memory lemmas in
[X86Effects](../../lean/Models/AsmCrypto/X86Effects.lean) come from the
pinned x86lean library.

## Checked images

The [checker](../../tests/verification/check_aes_dependency.py) extracts
instruction arrays and offsets from the [Lean images](../../lean/Models/AsmCrypto/AES128CTRImage.lean).
Each digest covers the offset and byte count as little-endian 64-bit words,
followed by the bytes, in the order shown. The checker requires unique
symbols and executable mappings, and excludes writable aliases and
overlapping relocations. It checks the trailing halfword at RISC-V fetch
boundaries. The first halfword of the S-box immediately follows the bitslice
routine on RISC-V.

All offsets below are in bytes from `crypto_aes128_ctr`.

| Object | x86-64 | ARM64 | RISC-V |
| --- | ---: | ---: | ---: |
| crypto_aes128_ctr | 0 | 0 | 0 |
| crypto_aes128_expand | 1248 | 1008 | 1536 |
| crypto_aes128_ctr_xor | 1616 | 1264 | 1808 |
| crypto_aes128_encrypt4 | 1856 | 1520 | 2304 |
| crypto_aes128_bitslice | 1984 | 1696 | 2464 |
| crypto_aes128_sbox | 3392 | 2528 | 3600 |
| crypto_aes128_mix | 5680 | 4096 | 4912 |
| Literal pool | 6280 | 4648 | 6218 |

## Composition

The three `Crypto.AES128CTR` namespaces expose `wrapper_success_serial`.
Given a well-formed call with sufficient room, the theorem provides an
execution, its instruction bound, the return state and equality of all
memory outside the AES stack and written output. This last property lets
a serial caller recover its own saved registers. The scheduled execution
theorems restrict preservation to borrowed bytes because an independent
thread may change other memory.

The RISC-V serial contract takes a `WrapperInvocation`. The standalone
scheduled theorem takes a `BoardInvocation` that adds the original
machine-mode board, RAM window and Sail state agreement requirements.
The QUIC user-mode proof needs its own instruction replay under Linux
virtual mappings. An entry state cannot have both privilege levels.

[QuicHpMaskCTR](../../lean/Proofs/QuicHpMaskCTR.lean) proves the reference
result for a 40-byte output and a 16-byte zero payload with offset 24.
The encrypted payload is the entire header protection block. The [QUIC wrapper](../formal/quic-hp-mask.md)
establishes the call arguments from the staged bytes, follows the return
to the two mask stores and joins the three trace segments. RISC-V replays
the decoded instructions in the Linux user-mode model.

The [linked vector test](../../tests/verification/check_hp_mask_linked_vectors.py)
uses the portable core convention on Linux, including for text extracted
from Mach-O and PE. It checks the status and all 256 bytes of the test
arena. The layouts exercise disjoint, adjacent, identical and partially
overlapping input ranges. The mask always has separate storage.

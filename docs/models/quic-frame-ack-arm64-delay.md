# ARM64 ACK delay scaling instructions

The model enumerates four instruction words of `quic_frame_ack` from the
linked ARM64 parser. The block takes the encoded delay from x9 and the
negotiated shift count from x10, then leaves the saturated unsigned delay
in x9. The model imports the pinned AArch64 decoder and instruction
semantics used by the repository's ARM64 proofs.
[Model](../../lean/Models/QuicFrameAckARM64Delay.lean)

The step relation requires a running state and an executable instruction
fetched from memory at the current PC. Its assumptions are the four code
words, their executable mappings and alignment, and a validated exponent
at most 20. The block advances the PC 16 bytes, writes registers and flags
only, and preserves memory and the stack pointer.
[Proof](../../lean/Proofs/QuicFrameAckARM64Delay.lean)

The statement begins with live register inputs at the shift block and
ends before the next store. The parser's scratch and call behavior are
outside this relation.

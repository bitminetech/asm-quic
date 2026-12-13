/*
 * asm-quic for RISC-V (RISC-V ELF psABI, LP64D): QUIC version 1 with TLS 1.3
 * in the libp2p TLS profile, for an Ethereum consensus client.
 * Requirements: docs/reference/. Layouts: include/quic.inc, include/state.inc.
 *
 * One object: this file includes the other parts of the core. Hashes,
 * ciphers and keys go through asm-crypto. Baseline RV64GC instructions
 * only. The functions and their steps follow the ARM64 core one for one;
 * frame.inc maps its registers. 8-byte loads and stores only touch 8-byte
 * aligned addresses.
 */
.set ISA_RISCV64, 1
.include "crypto.inc"
.include "hmac.inc"
.include "aes.inc"
.include "quic.inc"
.include "state.inc"
.include "platform.inc"
.include "frame.inc"

/* ---------------------------------------------------------------- Byte helpers */

/* quic_copy(dst, src, count) -> status. All three pointers are eight-byte aligned.
 * count points to a u64. The source and destination spans are disjoint. */
LOCAL_FUNCTION quic_copy
    UNWIND_END_PROLOGUE
    ld      a2, 0(a2)
    MOVE_BYTES_FORWARD
    li      a0, 0
    ret
END_FUNCTION quic_copy

/* quic_zero(dst, count) -> status. Count points to a u64. */
LOCAL_FUNCTION quic_zero
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    li      a3, 8
1:  bltu    a1, a3, 2f
    sd      zero, 0(a0)
    addi    a0, a0, 8
    addi    a1, a1, -8
    j       1b
2:  beqz    a1, 3f
    sb      zero, 0(a0)
    addi    a0, a0, 1
    addi    a1, a1, -1
    j       2b
3:  li      a0, 0
    ret
END_FUNCTION quic_zero

/* quic_equal(a, b, count, equal) -> status. All four pointers are eight-byte
 * aligned. Count and equal point to u64 words. Read both byte spans in full
 * and write a 0 or 1. */
LOCAL_FUNCTION quic_equal
    UNWIND_END_PROLOGUE
    ld      a2, 0(a2)
    li      a4, 0
1:  beqz    a2, 2f
    lbu     a5, 0(a0)
    lbu     a6, 0(a1)
    xor     a5, a5, a6
    or      a4, a4, a5
    addi    a0, a0, 1
    addi    a1, a1, 1
    addi    a2, a2, -1
    j       1b
2:  seqz    a4, a4
    sd      a4, 0(a3)
    li      a0, 0
    li      a4, 0
    li      a5, 0
    li      a6, 0
    ret
END_FUNCTION quic_equal

/* Compare two byte spans with a fixed count. Use two consecutive private
 * caller frame words for the count and result. Return the result to the caller
 * in the first integer return register. The callee always completes. */
.macro EQUAL_BYTES count, slot=0
    li      a2, \count
    sd      a2, (FL + \slot)(sp)
    addi    a2, sp, (FL + \slot)
    addi    a3, sp, (FL + \slot + 8)
    call    quic_equal
    ld      a0, (FL + \slot + 8)(sp)
.endm

/* Copy a fixed-length wire slice into an aligned caller slot. */
.macro STAGE_EQUAL source, count, slot
    addi    t0, sp, (FL + \slot)
    li      t1, \count
.Lstage_equal_\@:
    lbu     t2, 0(\source)
    sb      t2, 0(t0)
    addi    \source, \source, 1
    addi    t0, t0, 1
    addi    t1, t1, -1
    bnez    t1, .Lstage_equal_\@
    li      t2, 0
    addi    \source, sp, (FL + \slot)
.endm

.macro CLEAR_EQUAL count, slot
    .irp offset,0,8,16,24,32,40,48,56
    .if \offset < \count
    sd      zero, (FL + \slot + \offset)(sp)
    .endif
    .endr
.endm

.include "util.s"
.include "keys.s"
.include "cert.s"
.include "tls.s"
.include "conn.s"
.include "recovery.s"
.include "stream.s"
.include "recv.s"
.include "send.s"
.include "node.s"
.include "history.s"

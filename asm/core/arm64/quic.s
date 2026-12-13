/*
 * asm-quic for ARM64 (AAPCS64): QUIC version 1 with TLS 1.3 in the libp2p
 * TLS profile, for an Ethereum consensus client.
 * Requirements: docs/reference/. Layouts: include/quic.inc.
 *
 * One object: this file includes the other parts of the core. Hashes,
 * ciphers and keys go through asm-crypto.
 */
.set ISA_ARM64, 1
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
    ldr     x2, [x2]
    MOVE_BYTES_FORWARD
    mov     x0, #0
    ret
END_FUNCTION quic_copy

/* quic_zero(dst, count) -> status. Count points to a u64. */
LOCAL_FUNCTION quic_zero
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
1:  cmp     x1, #8
    b.lo    2f
    str     xzr, [x0], #8
    sub     x1, x1, #8
    b       1b
2:  cbz     x1, 3f
    strb    wzr, [x0], #1
    sub     x1, x1, #1
    b       2b
3:  mov     x0, #0
    ret
END_FUNCTION quic_zero

/* quic_equal(a, b, count, equal) -> status. All four pointers are eight-byte
 * aligned. Count and equal point to u64 words. Read both byte spans in full
 * and write a 0 or 1. */
LOCAL_FUNCTION quic_equal
    UNWIND_END_PROLOGUE
    ldr     x2, [x2]
    mov     x4, #0
1:  cbz     x2, 2f
    ldrb    w5, [x0], #1
    ldrb    w6, [x1], #1
    eor     w5, w5, w6
    orr     x4, x4, x5
    sub     x2, x2, #1
    b       1b
2:  cmp     x4, #0
    cset    x4, eq
    str     x4, [x3]
    mov     x4, #0
    mov     x5, #0
    mov     x6, #0
    subs    x0, x2, #0
    ret
END_FUNCTION quic_equal

/* Compare two byte spans with a fixed count. Use two consecutive private
 * caller frame words for the count and result. Return the result to the caller
 * in the first integer return register. The callee always completes. */
.macro EQUAL_BYTES count, slot=0
    mov     x2, #\count
    str     x2, [sp, #\slot]
    add     x2, sp, #\slot
    add     x3, sp, #(\slot + 8)
    bl      quic_equal
    ldr     x0, [sp, #(\slot + 8)]
.endm

/* Copy a fixed-length wire slice into an aligned caller slot. */
.macro STAGE_EQUAL source, count, slot
    add     x9, sp, #\slot
    mov     x10, #\count
.Lstage_equal_\@:
    ldrb    w11, [\source], #1
    strb    w11, [x9], #1
    subs    x10, x10, #1
    b.ne    .Lstage_equal_\@
    mov     w11, wzr
    add     \source, sp, #\slot
.endm

.macro CLEAR_EQUAL count, slot
    .irp offset,0,16,32,48
    .if \offset < \count
    stp     xzr, xzr, [sp, #(\slot + \offset)]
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

/*
 * asm-quic for x86-64 (System V AMD64 psABI), AT&T syntax: QUIC version 1
 * with TLS 1.3 in the libp2p TLS profile, for an Ethereum consensus client.
 * Requirements: docs/reference/. Layouts: include/quic.inc, include/state.inc.
 *
 * One object: this file includes the other parts of the core. Hashes,
 * ciphers and keys go through asm-crypto. Baseline x86-64 instructions only.
 * The functions and their steps follow the ARM64 core one for one; frame.inc
 * maps its registers. Every call may change rax, rcx, rdx, rsi, rdi, r8-r11
 * and the xmm registers. Arguments: rdi, rsi, rdx, rcx, r8, r9, then r10 for
 * a seventh of a local function; results in rax, then rdx.
 */
.set ISA_X86_64, 1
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
    mov     (%rdx), %rcx
    rep movsb
    mov     $0, %eax
    ret
END_FUNCTION quic_copy

/* quic_zero(dst, count) -> status. Count points to a u64. */
LOCAL_FUNCTION quic_zero
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    mov     $0, %eax
    rep stosb
    ret
END_FUNCTION quic_zero

/* quic_equal(a, b, count, equal) -> status. All four pointers are eight-byte
 * aligned. Count and equal point to u64 words. Read both byte spans in full
 * and write a 0 or 1. */
LOCAL_FUNCTION quic_equal
    UNWIND_END_PROLOGUE
    mov     (%rdx), %rdx
    mov     $0, %r8d
1:  test    %rdx, %rdx
    jz      2f
    movzbl  (%rdi), %eax
    movzbl  (%rsi), %r9d
    xor     %r9d, %eax
    or      %eax, %r8d
    inc     %rdi
    inc     %rsi
    dec     %rdx
    jmp     1b
2:  mov     $0, %eax
    cmp     $0, %r8d
    sete    %al
    mov     %rax, (%rcx)
    mov     $0, %r8d
    mov     $0, %r9d
    sub     %eax, %eax
    ret
END_FUNCTION quic_equal

/* Compare two byte spans with a fixed count. Use two consecutive private
 * caller frame words for the count and result. Return the result to the caller
 * in the first integer return register. The callee always completes. */
.macro EQUAL_BYTES count, slot=0
    movq    $(\count), (32 + \slot)(%rsp)
    lea     (32 + \slot)(%rsp), %rdx
    lea     (40 + \slot)(%rsp), %rcx
    call    quic_equal
    mov     (40 + \slot)(%rsp), %rax
.endm

/* Copy a fixed-length wire slice into an aligned caller slot. */
.macro STAGE_EQUAL source, count, slot
    xor     %ecx, %ecx
.Lstage_equal_\@:
    movzbl  (\source,%rcx), %r10d
    movb    %r10b, (32 + \slot)(%rsp,%rcx)
    inc     %rcx
    cmp     $(\count), %rcx
    jb      .Lstage_equal_\@
    xor     %r10d, %r10d
    lea     (32 + \slot)(%rsp), \source
.endm

.macro CLEAR_EQUAL count, slot
    .irp offset,0,8,16,24,32,40,48,56
    .if \offset < \count
    movq    $(0), (32 + \slot + \offset)(%rsp)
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

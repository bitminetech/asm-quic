/*
 * Loss detection and congestion control of RFC 9002: the ring of sent
 * packets, acknowledgements and RTT samples, the packet and time thresholds,
 * the probe timeout, and NewReno. Also the packet numbers received, for ACK
 * frames. rbx the implicit connection for helpers that use it.
 */

.set K_PACKET_THRESHOLD, 3
.set K_GRANULARITY, 1000                /* 1 ms */

/* ---------------------------------------------------------------- Packet numbers received */

/*
 * quic_recv_pn(space, pn) -> 1 when pn was received before, else 0 after it
 * is added to the ranges of the space (largest first, at most SP_MAX_RANGES;
 * the smallest range goes when they are full). r12 the space, r13 pn,
 * X23 the ranges, X24 their count, X25 the index.
 */
LOCAL_FUNCTION quic_recv_pn
    ENTER   0
    mov     %rdi, %r12
    mov     %rsi, %r13
    lea     SP_RANGES(%r12), %rax
    mov     %rax, X23(%rsp)
    mov     SP_NRANGES(%r12), %rax
    mov     %rax, X24(%rsp)
    movq    $0, X25(%rsp)                   /* index */
1:  mov     X25(%rsp), %rcx
    cmp     X24(%rsp), %rcx
    jae     6f                              /* below every range: a new last range */
    mov     %rcx, %r8
    shl     $4, %r8
    add     X23(%rsp), %r8
    mov     (%r8), %r9                      /* smallest */
    mov     8(%r8), %r10                    /* largest */
    cmp     %r13, %r10
    jb      2f
    cmp     %r9, %r13
    jae     90f                             /* inside: a duplicate */
    lea     -1(%r9), %r11
    cmp     %r11, %r13
    jne     3f
    mov     %r13, (%r8)                     /* just below: the range grows down */
    lea     1(%rcx), %rdx                   /* joins the next range */
    cmp     X24(%rsp), %rdx
    jae     80f
    mov     16(%r8), %r9
    mov     24(%r8), %r10
    inc     %r10
    cmp     %r13, %r10
    jne     80f
    mov     %r9, (%r8)
    mov     %r12, %rdi
    mov     %rdx, X26(%rsp)
    lea     X26(%rsp), %rsi
    call    quic_range_remove
    jmp     80f
3:  incq    X25(%rsp)
    jmp     1b
2:  lea     1(%r10), %r11                   /* above this range */
    cmp     %r11, %r13
    jne     5f
    mov     %r13, 8(%r8)                    /* just above: grows up; it cannot touch the range before */
    jmp     80f
5:  mov     X25(%rsp), %rsi
    jmp     7f
6:  mov     X24(%rsp), %rsi
7:  mov     %rsi, X25(%rsp)
    mov     %r13, X26(%rsp)
    mov     %r12, %rdi
    lea     X25(%rsp), %rsi
    lea     X26(%rsp), %rdx
    call    quic_range_insert
80: xor     %eax, %eax
    jmp     9f
90: mov     $1, %eax
9:  LEAVE   0
END_FUNCTION quic_recv_pn

/* quic_range_insert(space, index, pn) -> status: insert [*pn, *pn] at *index. */
LOCAL_FUNCTION quic_range_insert
    UNWIND_END_PROLOGUE
    mov     SP_NRANGES(%rdi), %r8
    mov     (%rsi), %rsi
    cmp     $SP_MAX_RANGES, %r8
    ja      4f
    cmp     %r8, %rsi
    ja      4f
    cmp     $SP_MAX_RANGES, %rsi
    je      5f
    cmp     $SP_MAX_RANGES, %r8
    jb      1f
    dec     %r8
1:  mov     (%rdx), %rdx
    mov     %r8, %r9
2:  cmp     %rsi, %r9
    jbe     3f
    mov     %r9, %rax
    shl     $4, %rax
    add     %rdi, %rax
    mov     (SP_RANGES - 16)(%rax), %r10
    mov     (SP_RANGES - 8)(%rax), %r11
    mov     %r10, SP_RANGES(%rax)
    mov     %r11, (SP_RANGES + 8)(%rax)
    dec     %r9
    jmp     2b
3:  shl     $4, %rsi
    add     %rdi, %rsi
    mov     %rdx, SP_RANGES(%rsi)
    mov     %rdx, (SP_RANGES + 8)(%rsi)
    inc     %r8
    mov     %r8, SP_NRANGES(%rdi)
5:  xor     %eax, %eax
    ret
4:  mov     $QUIC_INVALID_ARGUMENT, %eax
    ret
END_FUNCTION quic_range_insert

/* quic_range_remove(space, index) -> status: remove the range at *index. */
LOCAL_FUNCTION quic_range_remove
    UNWIND_END_PROLOGUE
    mov     SP_NRANGES(%rdi), %rdx
    mov     (%rsi), %rsi
    cmp     $SP_MAX_RANGES, %rdx
    ja      3f
    cmp     %rdx, %rsi
    jae     3f
    lea     SP_RANGES(%rdi), %rcx
1:  lea     1(%rsi), %r8
    cmp     %rdx, %r8
    jae     2f
    mov     %r8, %r9
    shl     $4, %r9
    add     %rcx, %r9
    mov     (%r9), %rax
    mov     %rax, -16(%r9)
    mov     8(%r9), %rax
    mov     %rax, -8(%r9)
    mov     %r8, %rsi
    jmp     1b
2:  dec     %rdx
    mov     %rdx, SP_NRANGES(%rdi)
    xor     %eax, %eax
    ret
3:  mov     $QUIC_INVALID_ARGUMENT, %eax
    ret
END_FUNCTION quic_range_remove

/* ---------------------------------------------------------------- The ring of sent packets */

/* quic_ring_free(connection, out): write 1 when the ring has room. A leaf. */
LOCAL_FUNCTION quic_ring_free
    UNWIND_END_PROLOGUE
    mov     C_SENT_COUNT(%rdi), %rax
    cmp     C_SENT_CAP(%rdi), %rax
    setb    %al
    movzbl  %al, %eax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION quic_ring_free

/* quic_record_at(connection, index, offset): map an index below capacity
 * to a state-relative byte offset. The head is below capacity too, so the
 * sum wraps at most once. A leaf.
 */
LOCAL_FUNCTION quic_record_at
    UNWIND_END_PROLOGUE
    mov     C_SENT_HEAD(%rdi), %rax
    add     (%rsi), %rax
    mov     %rax, %rcx
    sub     C_SENT_CAP(%rdi), %rcx
    cmovae  %rcx, %rax
    shl     $7, %rax
    add     C_SENT(%rdi), %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_record_at

/* Borrow two distinct words from the caller's locals. All calls supply a
 * valid index, for which the status is always zero. Recover the pointer
 * using the caller's state base.
 */
.set RECORD_AT_LOCALS, 16
.macro RECORD_PTR extra=0
    mov     %rdi, (32 + \extra)(%rsp)
    mov     %rbx, %rdi
    lea     (32 + \extra)(%rsp), %rsi
    lea     (40 + \extra)(%rsp), %rdx
    call    quic_record_at
    mov     (40 + \extra)(%rsp), %rax
    add     %r15, %rax
.endm

/*
 * quic_history_reserve(state, request): reserve new chronological entries.
 * On pressure, retain only the suffix after the oldest eligible live
 * endpoint, then compact or allocate before publishing any state change.
 */
LOCAL_FUNCTION quic_history_reserve
    ENTER   0
    mov     %rdi, %r15
    mov     QHR_SLOTS(%rsi), %rbx
    test    %rbx, %rbx
    jz      9f
    cmp     ST_HEAP_SIZE(%r15), %rbx
    ja      8f
    mov     QHR_CONN(%rsi), %rbp
    add     %r15, %rbp
    mov     C_SENT(%rbp), %r8
    add     %r15, %r8                      /* ring base */
    mov     C_SENT_CAP(%rbp), %r12
    shl     $7, %r12
    add     %r8, %r12                      /* descriptor */
    mov     QPH_OFFSET(%r12), %r13
    mov     QPH_CAP(%r12), %rax
    mov     %rax, X23(%rsp)
    mov     QPH_COUNT(%r12), %rax
    mov     %rax, X24(%rsp)
    mov     X23(%rsp), %rcx
    sub     %rax, %rcx
    cmp     %rcx, %rbx
    jbe     9f

    /* Scan the chronological ring, wrapping at the descriptor. */
    mov     C_RTT_FIRST(%rbp), %r9
    mov     C_SENT_HEAD(%rbp), %r10
    mov     C_SENT_COUNT(%rbp), %r11
    shl     $7, %r10
    add     %r8, %r10
    lea     (%r15,%r13), %rax
    mov     %rax, X25(%rsp)                /* first retained history entry */
    cmp     $NONE, %r9
    je      2f
1:  test    %r11, %r11
    jz      2f
    mov     SR_INFO(%r10), %rax
    shr     $24, %rax
    and     $(SRF_LIVE | SRF_ELICIT), %eax
    cmp     $(SRF_LIVE | SRF_ELICIT), %eax
    jne     11f
    mov     SR_TIME(%r10), %rdx
    cmp     %r9, %rdx
    ja      3f
11: add     $SR_SIZE, %r10
    cmp     %r12, %r10
    cmove   %r8, %r10
    dec     %r11
    jmp     1b

2:  movq    $0, X24(%rsp)
    jmp     4f
3:  cmpq    $0, X24(%rsp)
    je      4f
    mov     X25(%rsp), %rax
    cmp     %rdx, QPH_TIME(%rax)
    ja      4f
    addq    $QPH_ENTRY_SIZE, X25(%rsp)
    decq    X24(%rsp)
    jmp     3b

4:  mov     %rbx, %rdi
    add     X24(%rsp), %rdi
    mov     %r13, X26(%rsp)
    cmp     X23(%rsp), %rdi
    jbe     5f
    imul    $QPH_ENTRY_SIZE, %rdi, %rdi
    call    quic_heap_alloc
    test    %rax, %rax
    jz      8f
    mov     %rax, X26(%rsp)
    mov     (HB_ORDER - HB_HEADER)(%r15,%rax), %ecx
    mov     $1, %eax
    shl     %cl, %rax
    sub     $HB_HEADER, %rax
    xor     %edx, %edx
    mov     $QPH_ENTRY_SIZE, %ecx
    div     %rcx
    mov     %rax, X23(%rsp)

5:  mov     X26(%rsp), %rdi
    add     %r15, %rdi
    mov     X25(%rsp), %rsi
    cmp     %rdi, %rsi
    je      7f
    mov     X24(%rsp), %rcx
6:  test    %rcx, %rcx
    jz      7f
    mov     QPH_PN(%rsi), %rax
    mov     QPH_TIME(%rsi), %rdx
    mov     QPH_INFO(%rsi), %r8
    mov     %rax, QPH_PN(%rdi)
    mov     %rdx, QPH_TIME(%rdi)
    mov     %r8, QPH_INFO(%rdi)
    add     $QPH_ENTRY_SIZE, %rsi
    add     $QPH_ENTRY_SIZE, %rdi
    dec     %rcx
    jmp     6b

7:  mov     X26(%rsp), %rax
    mov     %rax, QPH_OFFSET(%r12)
    mov     X23(%rsp), %rcx
    mov     %rcx, QPH_CAP(%r12)
    mov     X24(%rsp), %rcx
    mov     %rcx, QPH_COUNT(%r12)
    cmp     %r13, %rax
    je      9f
    mov     %r13, %rdi
    call    quic_heap_free
9:  xor     %eax, %eax
    jmp     10f
8:  mov     $QUIC_BUFFER_TOO_SMALL, %eax
10: LEAVE   0
END_FUNCTION quic_history_reserve

/*
 * quic_record_sent(space, pn, size, flags, frames, n): a new live record of a
 * packet sent now, with n frame refs; bytes in flight, the ack-eliciting count
 * and the loss timer follow. The caller checked quic_ring_free.
 * rbp space, r12 pn, r13 size, X23 flags, X24 frames, X25 n, X26 the record.
 */
LOCAL_FUNCTION quic_record_sent
    ENTER   RECORD_AT_LOCALS + SPACE_PTR_LOCALS + COPY_LOCALS
    mov     %rdi, %rbp
    mov     %rsi, %r12
    mov     %rdx, %r13
    mov     %rcx, X23(%rsp)
    mov     %r8, X24(%rsp)
    mov     %r9, X25(%rsp)
    mov     C_SENT_COUNT(%rbx), %rdi
    RECORD_PTR
    mov     %rax, X26(%rsp)
    incq    C_SENT_COUNT(%rbx)
    mov     %r12, SR_PN(%rax)
    mov     ST_NOW(%r15), %rcx
    mov     %rcx, SR_TIME(%rax)
    mov     X23(%rsp), %rcx
    or      $SRF_LIVE, %rcx
    movzwl  %r13w, %edx
    mov     %rbp, %r8
    shl     $16, %r8
    or      %r8, %rdx
    shl     $24, %rcx
    or      %rcx, %rdx
    mov     X25(%rsp), %r8
    shl     $32, %r8
    or      %r8, %rdx
    mov     %rdx, SR_INFO(%rax)
    lea     SR_FRAMES(%rax), %rdi
    mov     X24(%rsp), %rsi
    mov     X25(%rsp), %rdx
    shl     $4, %rdx
    COPY_BYTES RECORD_AT_LOCALS + SPACE_PTR_LOCALS
    testq   $SRF_FLIGHT, X23(%rsp)
    jz      1f
    add     %r13, C_IN_FLIGHT(%rbx)
1:  testq   $SRF_ELICIT, X23(%rsp)
    jz      2f
    mov     %rbp, %rsi
    SPACE_PTR RECORD_AT_LOCALS
    incq    SP_ELICIT(%rax)
    mov     ST_NOW(%r15), %rcx
    mov     %rcx, SP_LAST_ELICIT(%rax)
    mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    call    quic_set_loss_timer
2:  LEAVE   RECORD_AT_LOCALS + SPACE_PTR_LOCALS + COPY_LOCALS
END_FUNCTION quic_record_sent

/*
 * quic_record_gone(record, acked): a live record leaves: bytes in flight, the
 * ack-eliciting count and its frame refs follow (quic_ref_acked or
 * quic_ref_lost). rbp record, r12 acked, r13 its info, X23 flags, X24 refs
 * left, X25 the ref.
 */
LOCAL_FUNCTION quic_record_gone
    ENTER   SPACE_PTR_LOCALS
    mov     %rdi, %rbp
    mov     %rsi, %r12
    mov     SR_INFO(%rbp), %r13
    mov     %r13, %rax
    and     $~(SRF_LIVE << 24), %rax
    mov     %rax, SR_INFO(%rbp)
    mov     %r13, %rax
    shr     $24, %rax
    and     $0xFF, %eax                     /* flags */
    mov     %rax, X23(%rsp)
    test    $SRF_FLIGHT, %al
    jz      1f
    movzwl  %r13w, %eax
    mov     C_IN_FLIGHT(%rbx), %rcx
    sub     %rax, %rcx
    jae     11f
    xor     %ecx, %ecx
11: mov     %rcx, C_IN_FLIGHT(%rbx)
1:  testq   $SRF_ELICIT, X23(%rsp)
    jz      2f
    mov     %r13, %rsi
    shr     $16, %rsi
    and     $0xFF, %esi
    SPACE_PTR 0
    mov     SP_ELICIT(%rax), %rcx
    test    %rcx, %rcx
    jz      12f
    dec     %rcx
12: mov     %rcx, SP_ELICIT(%rax)
2:  mov     %r13, %rax                      /* the frame refs */
    shr     $32, %rax
    and     $0xFF, %eax
    mov     %rax, X24(%rsp)
    lea     SR_FRAMES(%rbp), %rax
    mov     %rax, X25(%rsp)
3:  cmpq    $0, X24(%rsp)
    je      9f
    mov     X25(%rsp), %rdi
    mov     %r13, %rsi
    shr     $16, %rsi
    and     $0xFF, %esi
    test    %r12, %r12
    jz      4f
    call    quic_ref_acked
    jmp     5f
4:  call    quic_ref_lost
5:  addq    $16, X25(%rsp)
    decq    X24(%rsp)
    jmp     3b
9:  LEAVE   SPACE_PTR_LOCALS
END_FUNCTION quic_record_gone

/* quic_ring_tidy(metadata, records) -> status. Scan the retired prefix. */
LOCAL_FUNCTION quic_ring_tidy
    UNWIND_END_PROLOGUE
    mov     0(%rdi), %r8                      /* capacity */
    mov     8(%rdi), %rcx                     /* head */
    mov     16(%rdi), %rdx                    /* remaining count */
1:  test    %rdx, %rdx
    jz      3f
    mov     %rcx, %rax
    shl     $7, %rax
    add     %rsi, %rax
    mov     SR_INFO(%rax), %rax
    test    $(SRF_LIVE << 24), %rax
    jnz     3f
    sub     $1, %rdx
    add     $1, %rcx
    cmp     %r8, %rcx
    jne     1b
    xor     %ecx, %ecx
    jmp     1b
3:  mov     %rcx, 8(%rdi)
    mov     %rdx, 16(%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION quic_ring_tidy

.macro RING_TIDY
    lea     C_SENT_CAP(%rbx), %rdi
    mov     C_SENT(%rbx), %rsi
    add     %r15, %rsi
    call    quic_ring_tidy
.endm

/*
 * quic_drop_space_records(space): every live record of the space leaves
 * without being acknowledged or lost (its keys are gone).
 * rbp space, r12 index, r13 the info.
 */
LOCAL_FUNCTION quic_drop_space_records
    ENTER   RECORD_AT_LOCALS + SPACE_PTR_LOCALS
    mov     %rdi, %rbp
    xor     %r12d, %r12d
1:  cmp     C_SENT_COUNT(%rbx), %r12
    jae     8f
    mov     %r12, %rdi
    RECORD_PTR
    inc     %r12
    mov     SR_INFO(%rax), %r13
    test    $(SRF_LIVE << 24), %r13
    jz      1b
    mov     %r13, %rcx
    shr     $16, %rcx
    and     $0xFF, %ecx
    cmp     %rbp, %rcx
    jne     1b
    mov     %r13, %rcx
    and     $~(SRF_LIVE << 24), %rcx
    mov     %rcx, SR_INFO(%rax)
    mov     %r13, %rcx
    shr     $24, %rcx
    test    $SRF_FLIGHT, %cl
    jz      1b
    movzwl  %r13w, %ecx
    mov     C_IN_FLIGHT(%rbx), %rdx
    sub     %rcx, %rdx
    jae     2f
    xor     %edx, %edx
2:  mov     %rdx, C_IN_FLIGHT(%rbx)
    jmp     1b
8:  mov     %rbp, %rsi
    SPACE_PTR RECORD_AT_LOCALS
    movq    $0, SP_ELICIT(%rax)
    RING_TIDY
    LEAVE   RECORD_AT_LOCALS + SPACE_PTR_LOCALS
END_FUNCTION quic_drop_space_records

/* ---------------------------------------------------------------- Frame refs */

/* quic_ref_acked(ref, space): a frame of an acknowledged packet. rbp the ref. */
LOCAL_FUNCTION quic_ref_acked
    ENTER   0
    mov     %rdi, %rbp
    movzbl  (%rbp), %eax
    cmp     $FR_STREAM, %eax
    je      1f
    cmp     $FR_RESET, %eax
    je      2f
    jmp     9f
1:  call    quic_ref_stream
    test    %rax, %rax
    jz      9f
    mov     %rax, %rdi
    mov     8(%rbp), %rsi
    shl     $16, %rsi
    shr     $16, %rsi
    movzwl  14(%rbp), %edx
    movzbl  1(%rbp), %ecx
    and     $1, %ecx
    call    quic_stream_acked
    jmp     9f
2:  call    quic_ref_stream
    test    %rax, %rax
    jz      9f
    lea     S_FLAGS(%rax), %rdi
    call    quic_stream_reset_acked
9:  LEAVE   0
END_FUNCTION quic_ref_acked

/* quic_ref_lost(ref, space): a frame of a lost packet goes out again. rbp the ref, r12 the space, then a flag. */
LOCAL_FUNCTION quic_ref_lost
    ENTER   SPACE_PTR_LOCALS
    mov     %rdi, %rbp
    mov     %rsi, %r12
    movzbl  (%rbp), %eax
    cmp     $FR_CRYPTO, %eax
    jne     1f
    mov     %r12, %rsi
    SPACE_PTR 0
    testq   $SPF_DISCARDED, SP_FLAGS(%rax)
    jnz     9f
    mov     8(%rbp), %rcx
    shl     $16, %rcx
    shr     $16, %rcx
    cmp     SP_CTX_SENT(%rax), %rcx
    jae     9f
    mov     %rcx, SP_CTX_SENT(%rax)
    jmp     9f
1:  cmp     $FR_STREAM, %eax
    jne     2f
    call    quic_ref_stream
    test    %rax, %rax
    jz      9f
    mov     %rax, %rdi
    mov     8(%rbp), %rsi
    shl     $16, %rsi
    shr     $16, %rsi
    movzwl  14(%rbp), %edx
    movzbl  1(%rbp), %ecx
    and     $1, %ecx
    call    quic_stream_lost
    jmp     9f
2:  mov     $CF_MAX_DATA, %ecx
    cmp     $FR_MAX_DATA, %eax
    je      7f
    mov     $CF_MAX_STREAMS, %ecx
    cmp     $FR_MAX_STREAMS, %eax
    je      7f
    mov     $CF_DONE_FRAME, %ecx
    cmp     $FR_DONE, %eax
    je      7f
    cmp     $FR_RETIRE, %eax
    jne     3f
    movl    4(%rbp), %ecx
    mov     %rcx, C_RETIRE_SEQ(%rbx)
    jmp     9f
3:  mov     $SF_MSD, %ecx
    cmp     $FR_MAX_STREAM_DATA, %eax
    je      4f
    mov     $SF_RESET_SEND, %ecx
    cmp     $FR_RESET, %eax
    je      4f
    mov     $SF_STOP_SEND, %ecx
    cmp     $FR_STOP, %eax
    jne     9f
4:  mov     %rcx, %r12
    call    quic_ref_stream
    test    %rax, %rax
    jz      9f
    or      %r12, S_FLAGS(%rax)
    jmp     9f
7:  or      %rcx, C_FLAGS(%rbx)
9:  LEAVE   SPACE_PTR_LOCALS
END_FUNCTION quic_ref_lost

/* quic_ref_stream() -> the live stream of the ref at rbp when its generation matches, or 0. */
LOCAL_FUNCTION quic_ref_stream
    ENTER   STREAM_PTR_LOCALS
    movl    4(%rbp), %edi
    cmp     ST_STREAM_COUNT(%r15), %rdi
    jae     8f
    STREAM_PTR
    cmpl    $0, S_USED(%rax)
    je      8f
    movzwl  S_GEN(%rax), %ecx
    movzwl  2(%rbp), %edx
    cmp     %edx, %ecx
    jne     8f
    jmp     9f
8:  xor     %eax, %eax
9:  LEAVE   STREAM_PTR_LOCALS
END_FUNCTION quic_ref_stream

/* ---------------------------------------------------------------- Acknowledgements */

/*
 * quic_on_ack(space, ranges, n, ack_delay): an ACK frame of the space: n
 * ranges (smallest, largest), largest first; ack_delay in microseconds. The
 * records and persistent history it covers are marked before loss detection.
 * A newly acknowledged largest packet supplies the RTT sample when any newly
 * acknowledged packet elicited an ACK. Detected losses precede ACK growth.
 * The Handshake largest-ACK field is sticky peer-validation evidence.
 */
.set OA_LARGEST_TIME, 0
.set OA_SAVE, 8                         /* a record and its info, over a call */
.set OA_RTT_LATEST, 16
.set OA_RTT_DELAY, 24
.set OA_UNDERUSED, 32
.set OA_FRAME, 48
LOCAL_FUNCTION quic_on_ack
    ENTER   RECORD_AT_LOCALS + SPACE_PTR_LOCALS, OA_FRAME
    mov     %rdi, %rbp
    mov     %rsi, %r12
    mov     %rdx, %r13
    mov     %rcx, X23(%rsp)
    movq    $0, X25(%rsp)
    test    %r13, %r13
    jz      9f
    mov     C_FLAGS(%rbx), %rax
    and     $CF_CWND_UNDERUSED, %eax
    mov     %rax, (32 + OA_UNDERUSED)(%rsp)
    mov     %rbp, %rsi
    SPACE_PTR RECORD_AT_LOCALS, OA_FRAME
    mov     %rax, X26(%rsp)
    mov     8(%r12), %rcx                   /* the largest acknowledged */
    mov     SP_LARGEST_ACKED(%rax), %rdx
    cmp     $-1, %rdx
    jne     10f
    cmp     $SPACE_HANDSHAKE, %rbp
    jne     1f
    cmpq    $0, C_ROLE(%rbx)
    jne     1f
    testq   $CF_CONFIRMED, C_FLAGS(%rbx)
    jnz     1f
    orq     $8, X25(%rsp)                 /* first evidence of peer validation */
    jmp     1f
10: cmp     %rdx, %rcx
    jbe     2f
1:  mov     %rcx, SP_LARGEST_ACKED(%rax)
2:  mov     C_SENT(%rbx), %r9
    test    %r9, %r9
    jz      28f
    mov     C_SENT_CAP(%rbx), %rax
    shl     $7, %rax
    add     %r9, %rax
    add     %r15, %rax
    mov     QPH_COUNT(%rax), %rdi
    mov     QPH_OFFSET(%rax), %rax
    add     %r15, %rax
20: test    %rdi, %rdi
    jz      28f
    mov     QPH_INFO(%rax), %rcx
    and     $QPH_SPACE_MASK, %ecx
    cmp     %rbp, %rcx
    jne     27f
    mov     QPH_PN(%rax), %rdx
    xor     %r8d, %r8d
21: cmp     %r13, %r8
    jae     27f
    mov     %r8, %r9
    shl     $4, %r9
    add     %r12, %r9
    inc     %r8
    cmp     (%r9), %rdx
    jb      21b
    cmp     8(%r9), %rdx
    ja      21b
    orq     $QPH_ACKED, QPH_INFO(%rax)
27: add     $QPH_ENTRY_SIZE, %rax
    dec     %rdi
    jmp     20b
28: movq    $0, X24(%rsp)
3:  mov     X24(%rsp), %rdi
    cmp     C_SENT_COUNT(%rbx), %rdi
    jae     6f
    RECORD_PTR OA_FRAME
    incq    X24(%rsp)
    mov     SR_INFO(%rax), %rcx
    test    $(SRF_LIVE << 24), %rcx
    jz      3b
    mov     %rcx, %rdx
    shr     $16, %rdx
    and     $0xFF, %edx
    cmp     %rbp, %rdx
    jne     3b
    mov     SR_PN(%rax), %rdx
    xor     %r8d, %r8d                      /* is it in a range? */
4:  cmp     %r13, %r8
    jae     3b
    mov     %r8, %r9
    shl     $4, %r9
    add     %r12, %r9
    mov     (%r9), %r10
    mov     8(%r9), %r11
    inc     %r8
    cmp     %r10, %rdx
    jb      4b
    cmp     %r11, %rdx
    ja      4b
    orq     $1, X25(%rsp)
    mov     %rcx, %r9
    shr     $24, %r9
    test    $SRF_ELICIT, %r9b
    jz      5f
    orq     $2, X25(%rsp)
5:  cmp     8(%r12), %rdx
    jne     51f
    orq     $4, X25(%rsp)
    mov     SR_TIME(%rax), %r9
    mov     %r9, (32 + OA_LARGEST_TIME)(%rsp)
51: test    $(SRF_FLIGHT << 24), %rcx
    jz      52f
    orq     $(SRF_ACK_BATCH << 24), SR_INFO(%rax)
52: mov     %rax, %rdi
    mov     $1, %esi
    call    quic_record_gone
    jmp     3b
6:  cmpq    $0, X25(%rsp)
    je      9f
    mov     X25(%rsp), %rax
    and     $6, %eax
    cmp     $6, %eax
    jne     7f
    mov     ST_NOW(%r15), %rax
    cmp     $NONE, %rax
    je      7f
    sub     (32 + OA_LARGEST_TIME)(%rsp), %rax
    jb      7f
    mov     %rax, (32 + OA_RTT_LATEST)(%rsp)
    xor     %eax, %eax
    cmp     $SPACE_APP, %rbp
    jne     61f
    mov     X23(%rsp), %rax
61: mov     %rax, (32 + OA_RTT_DELAY)(%rsp)
    mov     %rbx, %rdi
    lea     (32 + OA_RTT_LATEST)(%rsp), %rsi
    lea     (32 + OA_RTT_DELAY)(%rsp), %rdx
    lea     ST_NOW(%r15), %rcx
    call    quic_rtt_sample
7:  testq   $1, X25(%rsp)
    jz      81f
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, (32 + OA_SAVE)(%rsp)
    mov     %rbp, (40 + OA_SAVE)(%rsp)
    mov     %r15, %rdi
    lea     (32 + OA_SAVE)(%rsp), %rsi
    call    quic_detect_loss
    movq    $0, X24(%rsp)
73: mov     X24(%rsp), %rdi
    cmp     C_SENT_COUNT(%rbx), %rdi
    jae     77f
    RECORD_PTR OA_FRAME
    incq    X24(%rsp)
    mov     SR_INFO(%rax), %rcx
    test    $(SRF_ACK_BATCH << 24), %rcx
    jz      73b
    andq    $~(SRF_ACK_BATCH << 24), SR_INFO(%rax)
    mov     SR_TIME(%rax), %rdi
    movzwl  %cx, %esi
    mov     %rdi, (32 + OA_SAVE)(%rsp)
    mov     %rsi, (40 + OA_SAVE)(%rsp)
    lea     C_CC_BASE(%rbx), %rdi
    lea     (32 + OA_SAVE)(%rsp), %rsi
    lea     (40 + OA_SAVE)(%rsp), %rdx
    lea     (32 + OA_UNDERUSED)(%rsp), %rcx
    call    quic_cc_acked
    jmp     73b
77: RING_TIDY
78: cmpq    $0, C_ROLE(%rbx)
    jne     80f
    testq   $CF_CONFIRMED, C_FLAGS(%rbx)
    jnz     80f
    mov     $SPACE_HANDSHAKE, %esi
    SPACE_PTR RECORD_AT_LOCALS, OA_FRAME
    cmpq    $NONE, SP_LARGEST_ACKED(%rax)
    je      81f
80: movq    $0, C_PTO_COUNT(%rbx)
81: mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    call    quic_set_loss_timer
9:  xor     %eax, %eax
    LEAVE   RECORD_AT_LOCALS + SPACE_PTR_LOCALS, OA_FRAME
END_FUNCTION quic_on_ack

/* quic_rtt_sample(conn, latest, ack_delay, now) -> status. See docs/reference/recovery.md. */
LOCAL_FUNCTION quic_rtt_sample
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    mov     %rsi, C_RTT_LATEST(%rdi)
    cmpq    $-1, C_RTT_FIRST(%rdi)
    jne     1f
    mov     (%rcx), %rax
    mov     %rax, C_RTT_FIRST(%rdi)
    mov     %rsi, C_RTT_MIN(%rdi)
    mov     %rsi, C_RTT_SMOOTH(%rdi)
    shr     $1, %rsi
    mov     %rsi, C_RTT_VAR(%rdi)
    jmp     9f
1:  mov     C_RTT_MIN(%rdi), %r8
    cmp     %r8, %rsi
    jae     11f
    mov     %rsi, %r8
11: mov     %r8, C_RTT_MIN(%rdi)
    mov     (%rdx), %rdx
    testq   $CF_CONFIRMED, C_FLAGS(%rdi)
    jz      2f
    mov     C_P_ACK_DELAY(%rdi), %rcx
    cmp     %rcx, %rdx
    jb      2f
    mov     %rcx, %rdx
2:  mov     %rsi, %r9
    sub     %r8, %r9
    cmp     %rdx, %r9                       /* latest - minimum >= delay */
    jb      3f
    sub     %rdx, %rsi
3:  mov     C_RTT_SMOOTH(%rdi), %r10
    mov     %r10, %r11
    sub     %rsi, %r11
    jae     31f
    neg     %r11                            /* |old smoothed - adjusted| */
31: mov     C_RTT_VAR(%rdi), %rdx
    /* floor(((d-1)*a+b)/d) = a - (a/d) + (b/d) - ((b%d) < (a%d)). */
    mov     %rdx, %rax
    shr     $2, %rax
    mov     %rdx, %r8
    sub     %rax, %r8
    mov     %r11, %rcx
    shr     $2, %rcx
    add     %rcx, %r8
    and     $3, %edx
    and     $3, %r11d
    cmp     %rdx, %r11
    sbb     $0, %r8
    mov     %r8, C_RTT_VAR(%rdi)
    mov     %r10, %rax
    shr     $3, %rax
    mov     %r10, %r8
    sub     %rax, %r8
    mov     %rsi, %rcx
    shr     $3, %rcx
    add     %rcx, %r8
    and     $7, %r10d
    and     $7, %esi
    cmp     %r10, %rsi
    sbb     $0, %r8
    mov     %r8, C_RTT_SMOOTH(%rdi)
9:  xor     %eax, %eax
    ret
END_FUNCTION quic_rtt_sample

/* Persistent-congestion sweep state, above the record and space lookup words. */
.set DL_HIST, 64
.set DL_REMAIN, 72
.set DL_EARLIEST, 80
.set DL_LAST, 88
.set DL_SPAN, 96
.set DL_PC_LOCALS, 48
/* quic_detect_loss(state, request) -> status: RFC 9002 Appendix A.10.
 * An age cutoff of NONE means no send time is old enough. An overflowing
 * delay cannot be reached within the clock domain. Pending deadlines at or
 * above NONE do not participate in the minimum schedulable deadline.
 * Sweep ACK history strictly before each newly lost endpoint. A new ACK
 * splits possible spans, but the preceding endpoint remains usable if its
 * timestamp equals the ACK timestamp.
 */
LOCAL_FUNCTION quic_detect_loss
    ENTER   RECORD_AT_LOCALS + SPACE_PTR_LOCALS + DL_PC_LOCALS
    mov     %rdi, %r15
    mov     QDL_CONN(%rsi), %rbx
    add     %r15, %rbx
    mov     QDL_SPACE(%rsi), %rbp
    cmp     $SPACE_APP, %rbp
    ja      8f
    mov     %rbp, %rsi
    SPACE_PTR RECORD_AT_LOCALS
    mov     %rax, %r12
    movq    $NONE, SP_LOSS_TIME(%r12)
    mov     SP_LARGEST_ACKED(%r12), %rax
    mov     %rax, X25(%rsp)
    cmp     $-1, %rax
    je      9f
    mov     C_RTT_LATEST(%rbx), %rax
    mov     C_RTT_SMOOTH(%rbx), %rcx
    cmp     %rcx, %rax
    ja      11f
    mov     %rcx, %rax
11: mov     %rax, %r13
    shr     $3, %r13
    add     %rax, %r13
    jnc     10f
    mov     $NONE, %r13
    jmp     15f
10: cmp     $K_GRANULARITY, %r13
    ja      12f
    mov     $K_GRANULARITY, %r13d
12: mov     ST_NOW(%r15), %rax
    sub     %r13, %rax
    jae     13f
15: mov     $NONE, %rax
13: mov     %rax, X23(%rsp)
    movq    $0, X26(%rsp)
    movq    $0, X24(%rsp)
    movq    $0, DL_EARLIEST(%rsp)
    movq    $0, DL_LAST(%rsp)
    movq    $0, DL_SPAN(%rsp)
    movq    $0, DL_REMAIN(%rsp)
    cmpq    $0, C_SENT_COUNT(%rbx)
    je      5f
    mov     C_SENT_CAP(%rbx), %rax
    shl     $7, %rax
    add     C_SENT(%rbx), %rax
    add     %r15, %rax
    mov     QPH_COUNT(%rax), %rcx
    mov     %rcx, DL_REMAIN(%rsp)
    mov     QPH_OFFSET(%rax), %rax
    add     %r15, %rax
    mov     %rax, DL_HIST(%rsp)
1:  mov     X24(%rsp), %rdi
    cmp     C_SENT_COUNT(%rbx), %rdi
    jae     5f
    RECORD_PTR
    incq    X24(%rsp)
    mov     SR_INFO(%rax), %rcx
    test    $(SRF_LIVE << 24), %rcx
    jz      1b
    mov     %rcx, %rdx
    shr     $16, %rdx
    and     $0xFF, %edx
    cmp     %rbp, %rdx
    jne     1b
    mov     SR_PN(%rax), %rdx
    cmp     X25(%rsp), %rdx
    ja      1b
    mov     SR_TIME(%rax), %r8
    mov     X25(%rsp), %r9
    sub     %rdx, %r9
    cmp     $K_PACKET_THRESHOLD, %r9
    jae     2f
    cmpq    $NONE, X23(%rsp)
    je      14f
    cmp     X23(%rsp), %r8
    jbe     2f
14: add     %r13, %r8
    jc      1b
    cmp     SP_LOSS_TIME(%r12), %r8
    jae     1b
    mov     %r8, SP_LOSS_TIME(%r12)
    jmp     1b
2:  shr     $24, %rcx                       /* lost */
    test    $SRF_FLIGHT, %cl
    jz      21f
    cmp     X26(%rsp), %r8
    jbe     21f
    mov     %r8, X26(%rsp)
21: test    $SRF_ELICIT, %cl
    jz      3f
    cmp     C_RTT_FIRST(%rbx), %r8
    jbe     3f
    mov     DL_HIST(%rsp), %r9
    mov     DL_REMAIN(%rsp), %r10
    xor     %edx, %edx                     /* no crossed ACK barrier */
22: test    %r10, %r10
    jz      24f
    mov     QPH_TIME(%r9), %r11
    cmp     %r8, %r11
    jae     24f
    testb   $QPH_ACKED, QPH_INFO(%r9)
    jz      23f
    mov     %r11, %rdx
23: add     $QPH_ENTRY_SIZE, %r9
    dec     %r10
    jmp     22b
24: mov     %r9, DL_HIST(%rsp)
    mov     %r10, DL_REMAIN(%rsp)
    mov     DL_EARLIEST(%rsp), %r9
    test    %r9, %r9
    jz      25f
    test    %rdx, %rdx
    jz      26f
    mov     DL_LAST(%rsp), %r9
    cmp     %rdx, %r9
    je      26f
25: mov     %r8, %r9
26: mov     %r9, DL_EARLIEST(%rsp)
    mov     %r8, DL_LAST(%rsp)
    sub     %r9, %r8
    cmp     DL_SPAN(%rsp), %r8
    jbe     3f
    mov     %r8, DL_SPAN(%rsp)
3:  mov     %rax, %rdi
    xor     %esi, %esi
    call    quic_record_gone
    jmp     1b
5:  cmpq    $0, X26(%rsp)
    je      6f
    mov     %rbx, %rdi
    lea     X26(%rsp), %rsi
    lea     ST_NOW(%r15), %rdx
    call    quic_cc_lost
6:  cmpq    $0, DL_SPAN(%rsp)
    je      9f
    mov     %rbx, %rdi
    lea     DL_SPAN(%rsp), %rsi
    call    quic_persistent_congestion
9:  xor     %eax, %eax
    jmp     7f
8:  mov     $QUIC_INVALID_ARGUMENT, %eax
7:  LEAVE   RECORD_AT_LOCALS + SPACE_PTR_LOCALS + DL_PC_LOCALS
END_FUNCTION quic_detect_loss

/* ---------------------------------------------------------------- Congestion control (NewReno) */

/* quic_cc_acked(cc, sent_time, size, window_underused) -> status. See docs/reference/recovery.md. */
LOCAL_FUNCTION quic_cc_acked
    UNWIND_END_PROLOGUE
    mov     (%rcx), %rax
    test    %rax, %rax
    jz      7f
    xor     %eax, %eax
    ret
7:  mov     (%rsi), %rax
    cmp     CC_RECOVERY(%rdi), %rax
    jbe     9f
    mov     (%rdx), %rax
    mov     CC_CWND(%rdi), %r8
    cmp     CC_SSTHRESH(%rdi), %r8
    jb      2f
    test    %r8, %r8
    jz      8f
    mov     $MAX_DATAGRAM, %esi
    mul     %rsi
    jc      8f
    mov     $64, %ecx
    xor     %esi, %esi
    /* Extract the quotient from the most significant bit down. */
1:  sub     $1, %ecx
    shl     $1, %rsi
    mov     %rax, %r9
    shr     %cl, %r9
    cmp     %r8, %r9
    jb      3f
    mov     %r8, %r9
    shl     %cl, %r9
    sub     %r9, %rax
    add     $1, %rsi
3:  test    %ecx, %ecx
    jnz     1b
    mov     %rsi, %rax
2:  add     %r8, %rax
    jc      8f
    mov     %rax, CC_CWND(%rdi)
9:  xor     %eax, %eax
    ret
8:  mov     $QUIC_INVALID_ARGUMENT, %eax
    ret
END_FUNCTION quic_cc_acked

/* quic_cc_lost(conn, sent_time, now) -> status. See docs/reference/recovery.md. */
LOCAL_FUNCTION quic_cc_lost
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    cmp     C_RECOVERY(%rdi), %rax
    jbe     9f
    mov     (%rdx), %rax
    mov     %rax, C_RECOVERY(%rdi)
    mov     C_CWND(%rdi), %rax
    shr     $1, %rax
    mov     %rax, C_SSTHRESH(%rdi)
    cmp     $MINIMUM_WINDOW, %rax
    jae     1f
    mov     $MINIMUM_WINDOW, %eax
1:  mov     %rax, C_CWND(%rdi)
9:  xor     %eax, %eax
    ret
END_FUNCTION quic_cc_lost

/* ---------------------------------------------------------------- The loss detection timer */

/*
 * quic_set_loss_timer(conn, now): C_LOSS_AT: the earliest loss time of a space, else
 * the probe timeout of the earliest space with ack-eliciting packets in
 * flight (the Application space only after the handshake is confirmed).
 * A server unable to send under anti-amplification suppresses PTO. A
 * client without a Handshake ACK or confirmation retains anti-deadlock PTO
 * when there is no ack-eliciting flight (RFC 9002 Appendix A.8).
 * rbp index, r12 the earliest time, r13 the space record.
 */
LOCAL_FUNCTION quic_set_loss_timer
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    push    %r13
    UNWIND_PUSH %r13
    sub     $24, %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, %rbx
    mov     %rsi, 16(%rsp)
    mov     $NONE, %r12
    xor     %ebp, %ebp
1:  mov     %rbp, %rsi
    mov     %rsi, 0(%rsp)
    lea     0(%rsp), %rdi
    lea     8(%rsp), %rsi
    call    quic_space
    mov     8(%rsp), %rax
    lea     (%rbx,%rax), %rax
    mov     SP_LOSS_TIME(%rax), %rcx
    cmp     %r12, %rcx
    jae     11f
    mov     %rcx, %r12
11: inc     %rbp
    cmp     $3, %rbp
    jb      1b
    cmp     $-1, %r12
    jne     8f
    cmpq    $CS_CLOSING, C_STATE(%rbx)
    jae     8f
    cmpq    $0, C_ROLE(%rbx)
    je      12f
    testq   $CF_VALIDATED, C_FLAGS(%rbx)
    jnz     12f
    /* Compare unsigned 128-bit 3*rx with tx + the sender's datagram size. */
    mov     C_RX_BYTES(%rbx), %rax
    mov     $3, %ecx
    mul     %rcx
    mov     C_TX_BYTES(%rbx), %rcx
    xor     %r10d, %r10d
    add     $MAX_DATAGRAM, %rcx
    adc     $0, %r10
    cmp     %rcx, %rax
    sbb     %r10, %rdx
    jb      8f
12: xor     %ebp, %ebp
2:  mov     %rbp, %rsi
    mov     %rsi, 0(%rsp)
    lea     0(%rsp), %rdi
    lea     8(%rsp), %rsi
    call    quic_space
    mov     8(%rsp), %rax
    lea     (%rbx,%rax), %rax
    mov     %rax, %r13
    cmpq    $0, SP_ELICIT(%r13)
    je      3f
    cmp     $SPACE_APP, %rbp
    jne     21f
    testq   $CF_CONFIRMED, C_FLAGS(%rbx)
    jz      3f
21: mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %rsi, 0(%rsp)
    lea     0(%rsp), %rsi
    lea     8(%rsp), %rdx
    call    quic_pto_period
    test    %rax, %rax
    jnz     91f
    mov     8(%rsp), %rax
    jmp     92f
91: mov     $NONE, %rax
92:
    PTO_DEADLINE SP_LAST_ELICIT(%r13)
    cmp     %r12, %rax
    jae     3f
    mov     %rax, %r12
3:  inc     %rbp
    cmp     $3, %rbp
    jb      2b
    cmp     $-1, %r12
    jne     8f
    cmpq    $0, SP_ELICIT(%r13)             /* unconfirmed Application flight cannot trigger a probe */
    jne     8f
    cmpq    $0, C_ROLE(%rbx)                /* the anti-deadlock probe of a client */
    jne     8f
    testq   $CF_CONFIRMED, C_FLAGS(%rbx)
    jnz     8f
    cmpq    $NONE, (C_SPACES + SP_SIZE * SPACE_HANDSHAKE + SP_LARGEST_ACKED)(%rbx)
    jne     8f
    mov     %rbx, %rdi
    mov     $SPACE_INITIAL, %esi
    mov     %rsi, 0(%rsp)
    lea     0(%rsp), %rsi
    lea     8(%rsp), %rdx
    call    quic_pto_period
    test    %rax, %rax
    jnz     91f
    mov     8(%rsp), %rax
    jmp     92f
91: mov     $NONE, %rax
92:
    mov     16(%rsp), %rcx
    PTO_DEADLINE (%rcx)
    mov     %rax, %r12
8:  mov     %r12, C_LOSS_AT(%rbx)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $24, %rsp
    UNWIND_FREE 24
    pop     %r13
    UNWIND_POP %r13
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_set_loss_timer

/*
 * quic_on_loss_timer(): the loss detection timer fired: loss detection in the
 * space of the earliest loss time, or a probe timeout: the space of the
 * earliest probe sends an ack-eliciting probe, with its unacknowledged CRYPTO
 * data again, and the backoff doubles (RFC 9002 section 6.2.4).
 * rbp index, r12 the earliest, r13 its space, X23 the space record.
 */
LOCAL_FUNCTION quic_on_loss_timer
    ENTER   16 + SPACE_PTR_LOCALS
    mov     $NONE, %r12
    xor     %r13d, %r13d
    xor     %ebp, %ebp
1:  mov     %rbp, %rsi
    SPACE_PTR 16
    mov     SP_LOSS_TIME(%rax), %rcx
    cmp     %r12, %rcx
    jae     2f
    mov     %rcx, %r12
    mov     %rbp, %r13
2:  inc     %rbp
    cmp     $3, %rbp
    jb      1b
    cmp     $-1, %r12
    je      3f
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    mov     %r13, 40(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    quic_detect_loss
    RING_TIDY
    mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    call    quic_set_loss_timer
    jmp     9f
3:  mov     $NONE, %r13                     /* PTO: the space whose probe is earliest */
    xor     %ebp, %ebp
4:  mov     %rbp, %rsi
    SPACE_PTR 16
    mov     %rax, X23(%rsp)
    cmpq    $0, SP_ELICIT(%rax)
    je      5f
    cmp     $SPACE_APP, %rbp
    jne     41f
    testq   $CF_CONFIRMED, C_FLAGS(%rbx)
    jz      5f
41: mov     %rbx, %rdi
    mov     %rbp, %rsi
    PTO_PERIOD %rsi
    mov     X23(%rsp), %rcx
    PTO_DEADLINE SP_LAST_ELICIT(%rcx)
    cmp     %r12, %rax
    jae     5f
    mov     %rax, %r12
    mov     %rbp, %r13
5:  inc     %rbp
    cmp     $3, %rbp
    jb      4b
    cmp     $-1, %r13
    jne     6f
    mov     $SPACE_INITIAL, %r13d           /* the anti-deadlock probe: Handshake when its keys exist */
    mov     $SPACE_HANDSHAKE, %esi
    SPACE_PTR 16
    mov     SP_FLAGS(%rax), %rcx
    test    $SPF_TX, %cl
    jz      6f
    test    $SPF_DISCARDED, %cl
    jnz     6f
    mov     $SPACE_HANDSHAKE, %r13d
6:  mov     %r13, %rsi
    SPACE_PTR 16
    mov     %rax, X23(%rsp)
    orq     $SPF_PROBE, SP_FLAGS(%rax)
    cmp     $SPACE_APP, %r13
    je      7f
    mov     %r13, %rdi                      /* CRYPTO data not yet acknowledged goes out again */
    call    quic_crypto_unacked
    mov     X23(%rsp), %rcx
    cmp     SP_CTX_SENT(%rcx), %rax
    jae     7f
    mov     %rax, SP_CTX_SENT(%rcx)
7:  incq    C_PTO_COUNT(%rbx)
    mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    call    quic_set_loss_timer
9:  LEAVE   16 + SPACE_PTR_LOCALS
END_FUNCTION quic_on_loss_timer

/*
 * quic_crypto_unacked(space) -> the smallest CRYPTO offset in a live record of
 * the space; SP_CTX_SENT when there is none.
 * rbp space, r12 index, r13 the result.
 */
LOCAL_FUNCTION quic_crypto_unacked
    ENTER   RECORD_AT_LOCALS + SPACE_PTR_LOCALS
    mov     %rdi, %rbp
    mov     %rbp, %rsi
    SPACE_PTR RECORD_AT_LOCALS
    mov     SP_CTX_SENT(%rax), %r13
    xor     %r12d, %r12d
1:  cmp     C_SENT_COUNT(%rbx), %r12
    jae     8f
    mov     %r12, %rdi
    RECORD_PTR
    inc     %r12
    mov     SR_INFO(%rax), %rcx
    test    $(SRF_LIVE << 24), %rcx
    jz      1b
    mov     %rcx, %rdx
    shr     $16, %rdx
    and     $0xFF, %edx
    cmp     %rbp, %rdx
    jne     1b
    shr     $32, %rcx
    and     $0xFF, %ecx
    lea     SR_FRAMES(%rax), %rdx
2:  test    %rcx, %rcx
    jz      1b
    cmpb    $FR_CRYPTO, (%rdx)
    jne     3f
    mov     8(%rdx), %r8
    shl     $16, %r8
    shr     $16, %r8
    cmp     %r13, %r8
    jae     3f
    mov     %r8, %r13
3:  add     $16, %rdx
    dec     %rcx
    jmp     2b
8:  mov     %r13, %rax
    LEAVE   RECORD_AT_LOCALS + SPACE_PTR_LOCALS
END_FUNCTION quic_crypto_unacked

/* quic_persistent_congestion(conn, span) -> status. See docs/reference/recovery.md. */
LOCAL_FUNCTION quic_persistent_congestion
    UNWIND_END_PROLOGUE
    mov     C_RTT_VAR(%rdi), %rax
    mov     %rax, %rdx
    shr     $62, %rdx
    jnz     9f
    shl     $2, %rax
    cmp     $K_GRANULARITY, %rax
    jae     1f
    mov     $K_GRANULARITY, %eax
1:  add     C_RTT_SMOOTH(%rdi), %rax
    jc      9f
    add     C_P_ACK_DELAY(%rdi), %rax
    jc      9f
    /* Any overflow makes the duration too large for the unsigned span. */
    mov     %rax, %rdx
    add     %rax, %rax
    jc      9f
    add     %rdx, %rax
    jc      9f
    cmp     (%rsi), %rax
    jae     9f
    mov     C_RTT_LATEST(%rdi), %rax
    movq    $MINIMUM_WINDOW, C_CWND(%rdi)
    movq    $0, C_RECOVERY(%rdi)
    mov     %rax, C_RTT_MIN(%rdi)
9:  xor     %eax, %eax
    ret
END_FUNCTION quic_persistent_congestion

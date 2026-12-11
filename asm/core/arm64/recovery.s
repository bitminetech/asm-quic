/*
 * Loss detection and congestion control of RFC 9002: the ring of sent
 * packets, acknowledgements and RTT samples, the packet and time thresholds,
 * the probe timeout, and NewReno. Also the packet numbers received, for ACK
 * frames. x19 the implicit connection for helpers that use it.
 */

.set K_PACKET_THRESHOLD, 3
.set K_GRANULARITY, 1000                /* 1 ms */

/* ---------------------------------------------------------------- Packet numbers received */

/*
 * quic_recv_pn(space, pn) -> 1 when pn was received before, else 0 after it
 * is added to the ranges of the space (largest first, at most SP_MAX_RANGES;
 * the smallest range goes when they are full). x21 the space, x22 pn.
 */
LOCAL_FUNCTION quic_recv_pn
    ENTER   16
    mov     x21, x0
    mov     x22, x1
    add     x23, x21, #SP_RANGES
    ldr     x24, [x21, #SP_NRANGES]
    mov     x25, #0                         /* index */
1:  cmp     x25, x24
    b.hs    6f                              /* below every range: a new last range */
    add     x9, x23, x25, lsl #4
    ldp     x10, x11, [x9]                  /* smallest, largest */
    cmp     x22, x11
    b.hi    2f
    cmp     x22, x10
    b.hs    90f                             /* inside: a duplicate */
    sub     x12, x10, #1
    cmp     x22, x12
    b.ne    3f
    str     x22, [x9]                       /* just below: the range grows down */
    add     x13, x25, #1                    /* joins the next range */
    cmp     x13, x24
    b.hs    80f
    ldp     x14, x15, [x9, #16]
    add     x15, x15, #1
    cmp     x15, x22
    b.ne    80f
    str     x14, [x9]
    mov     x0, x21
    str     x13, [sp, #96]
    add     x1, sp, #96
    bl      quic_range_remove
    b       80f
3:  add     x25, x25, #1
    b       1b
2:  add     x12, x11, #1                    /* above this range */
    cmp     x22, x12
    b.ne    5f
    str     x22, [x9, #8]                   /* just above: grows up; it cannot touch the range before */
    b       80f
5:  mov     x13, x25
    b       7f
6:  mov     x13, x24
7:  str     x13, [sp, #96]
    str     x22, [sp, #104]
    mov     x0, x21
    add     x1, sp, #96
    add     x2, sp, #104
    bl      quic_range_insert
80: mov     x0, #0
    b       9f
90: mov     x0, #1
9:  LEAVE   16
END_FUNCTION quic_recv_pn

/* quic_range_insert(space, index, pn) -> status: insert [*pn, *pn] at *index. */
LOCAL_FUNCTION quic_range_insert
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #SP_NRANGES]
    ldr     x1, [x1]
    cmp     x3, #SP_MAX_RANGES
    b.hi    4f
    cmp     x1, x3
    b.hi    4f
    cmp     x1, #SP_MAX_RANGES
    b.eq    5f
    cmp     x3, #SP_MAX_RANGES
    b.lo    1f
    sub     x3, x3, #1
1:  ldr     x2, [x2]
    add     x4, x0, #SP_RANGES
    mov     x5, x3
2:  cmp     x5, x1
    b.ls    3f
    add     x6, x4, x5, lsl #4
    ldur    x7, [x6, #-16]
    ldur    x8, [x6, #-8]
    str     x7, [x6]
    str     x8, [x6, #8]
    sub     x5, x5, #1
    b       2b
3:  add     x6, x4, x1, lsl #4
    str     x2, [x6]
    str     x2, [x6, #8]
    add     x3, x3, #1
    str     x3, [x0, #SP_NRANGES]
5:  mov     x0, #0
    ret
4:  mov     x0, #QUIC_INVALID_ARGUMENT
    ret
END_FUNCTION quic_range_insert

/* quic_range_remove(space, index) -> status: remove the range at *index. */
LOCAL_FUNCTION quic_range_remove
    UNWIND_END_PROLOGUE
    ldr     x2, [x0, #SP_NRANGES]
    ldr     x1, [x1]
    cmp     x2, #SP_MAX_RANGES
    b.hi    3f
    cmp     x1, x2
    b.hs    3f
    add     x3, x0, #SP_RANGES
1:  add     x4, x1, #1
    cmp     x4, x2
    b.hs    2f
    add     x5, x3, x4, lsl #4
    ldr     x6, [x5]
    ldr     x7, [x5, #8]
    stur    x6, [x5, #-16]
    stur    x7, [x5, #-8]
    mov     x1, x4
    b       1b
2:  sub     x2, x2, #1
    str     x2, [x0, #SP_NRANGES]
    mov     x0, #0
    ret
3:  mov     x0, #QUIC_INVALID_ARGUMENT
    ret
END_FUNCTION quic_range_remove

/* ---------------------------------------------------------------- The ring of sent packets */

/* quic_ring_free(connection, out): write 1 when the ring has room. A leaf. */
LOCAL_FUNCTION quic_ring_free
    UNWIND_END_PROLOGUE
    ldr     x2, [x0, #C_SENT_COUNT]
    ldr     x3, [x0, #C_SENT_CAP]
    cmp     x2, x3
    cset    x2, lo
    str     x2, [x1]
    mov     x0, #0
    ret
END_FUNCTION quic_ring_free

/* quic_record_at(connection, index, offset): map an index below capacity
 * to a state-relative byte offset. The head is below capacity too, so the
 * sum wraps at most once. A leaf.
 */
LOCAL_FUNCTION quic_record_at
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #C_SENT_HEAD]
    ldr     x4, [x1]
    add     x3, x3, x4
    ldr     x4, [x0, #C_SENT_CAP]
    subs    x4, x3, x4
    csel    x3, x4, x3, hs
    lsl     x3, x3, #7
    ldr     x4, [x0, #C_SENT]
    add     x3, x4, x3
    str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION quic_record_at

/* Borrow two distinct words from the caller's locals. All calls supply a
 * valid index, for which the status is always zero. Recover the pointer
 * using the caller's state base.
 */
.set RECORD_AT_LOCALS, 16
.macro RECORD_PTR extra=0
    str     x0, [sp, #(96 + \extra)]
    mov     x0, x19
    add     x1, sp, #(96 + \extra)
    add     x2, sp, #(104 + \extra)
    bl      quic_record_at
    ldr     x0, [sp, #(104 + \extra)]
    add     x0, x27, x0
.endm

/*
 * quic_history_reserve(state, request): reserve new chronological entries.
 * On pressure, retain only the suffix after the oldest eligible live
 * endpoint, then compact or allocate before publishing any state change.
 */
LOCAL_FUNCTION quic_history_reserve
    ENTER   0
    mov     x27, x0
    ldr     x19, [x1, #QHR_SLOTS]
    cbz     x19, 9f
    ldr     x9, [x27, #ST_HEAP_SIZE]
    cmp     x19, x9
    b.hi    8f
    ldr     x20, [x1, #QHR_CONN]
    add     x20, x27, x20
    ldr     x9, [x20, #C_SENT]
    add     x9, x27, x9                    /* ring base */
    ldr     x10, [x20, #C_SENT_CAP]
    add     x21, x9, x10, lsl #7            /* descriptor */
    ldp     x22, x23, [x21, #QPH_OFFSET]
    ldr     x24, [x21, #QPH_COUNT]
    sub     x11, x23, x24
    cmp     x19, x11
    b.ls    9f

    /* Scan the chronological ring, wrapping at the descriptor. */
    ldr     x11, [x20, #C_RTT_FIRST]
    ldr     x12, [x20, #C_SENT_HEAD]
    ldr     x13, [x20, #C_SENT_COUNT]
    add     x12, x9, x12, lsl #7
    add     x25, x27, x22                   /* first retained history entry */
    cmn     x11, #1
    b.eq    2f
1:  cbz     x13, 2f
    ldr     x14, [x12, #SR_INFO]
    lsr     x14, x14, #24
    and     x14, x14, #(SRF_LIVE | SRF_ELICIT)
    cmp     x14, #(SRF_LIVE | SRF_ELICIT)
    b.ne    11f
    ldr     x14, [x12, #SR_TIME]
    cmp     x14, x11
    b.hi    3f
11: add     x12, x12, #SR_SIZE
    cmp     x12, x21
    csel    x12, x9, x12, eq
    sub     x13, x13, #1
    b       1b

2:  mov     x24, #0
    b       4f
3:  cbz     x24, 4f
    ldr     x9, [x25, #QPH_TIME]
    cmp     x9, x14
    b.hi    4f
    add     x25, x25, #QPH_ENTRY_SIZE
    sub     x24, x24, #1
    b       3b

4:  add     x10, x19, x24
    mov     x26, x22
    cmp     x10, x23
    b.ls    5f
    mov     x9, #QPH_ENTRY_SIZE
    mul     x0, x10, x9
    bl      quic_heap_alloc
    cbz     x0, 8f
    mov     x26, x0
    add     x9, x27, x26
    ldur    w10, [x9, #(HB_ORDER - HB_HEADER)]
    mov     x9, #1
    lsl     x9, x9, x10
    sub     x9, x9, #HB_HEADER
    mov     x10, #QPH_ENTRY_SIZE
    udiv    x23, x9, x10

5:  add     x9, x27, x26
    cmp     x9, x25
    b.eq    7f
    mov     x10, x24
6:  cbz     x10, 7f
    ldp     x11, x12, [x25]
    ldr     x13, [x25, #QPH_INFO]
    stp     x11, x12, [x9]
    str     x13, [x9, #QPH_INFO]
    add     x25, x25, #QPH_ENTRY_SIZE
    add     x9, x9, #QPH_ENTRY_SIZE
    sub     x10, x10, #1
    b       6b

7:  stp     x26, x23, [x21, #QPH_OFFSET]
    str     x24, [x21, #QPH_COUNT]
    cmp     x22, x26
    b.eq    9f
    mov     x0, x22
    bl      quic_heap_free
9:  mov     x0, #QUIC_OK
    b       10f
8:  mov     x0, #QUIC_BUFFER_TOO_SMALL
10: LEAVE   0
END_FUNCTION quic_history_reserve

/*
 * quic_record_sent(space, pn, size, flags, frames, n): a new live record of a
 * packet sent now, with n frame refs; bytes in flight, the ack-eliciting count
 * and the loss timer follow. The caller checked quic_ring_free.
 */
LOCAL_FUNCTION quic_record_sent
    ENTER   RECORD_AT_LOCALS + SPACE_PTR_LOCALS + COPY_LOCALS
    mov     x20, x0
    mov     x21, x1
    mov     x22, x2
    mov     x23, x3
    mov     x24, x4
    mov     x25, x5
    ldr     x0, [x19, #C_SENT_COUNT]
    RECORD_PTR
    mov     x26, x0
    ldr     x9, [x19, #C_SENT_COUNT]
    add     x9, x9, #1
    str     x9, [x19, #C_SENT_COUNT]
    str     x21, [x26, #SR_PN]
    ldr     x9, [x27, #ST_NOW]
    str     x9, [x26, #SR_TIME]
    orr     x9, x23, #SRF_LIVE
    and     x10, x22, #0xFFFF
    orr     x10, x10, x20, lsl #16
    orr     x10, x10, x9, lsl #24
    orr     x10, x10, x25, lsl #32
    str     x10, [x26, #SR_INFO]
    add     x0, x26, #SR_FRAMES
    mov     x1, x24
    lsl     x2, x25, #4
    COPY_BYTES RECORD_AT_LOCALS + SPACE_PTR_LOCALS
    tst     x23, #SRF_FLIGHT
    b.eq    1f
    ldr     x9, [x19, #C_IN_FLIGHT]
    add     x9, x9, x22
    str     x9, [x19, #C_IN_FLIGHT]
1:  tst     x23, #SRF_ELICIT
    b.eq    2f
    mov     x1, x20
    SPACE_PTR RECORD_AT_LOCALS
    ldr     x9, [x0, #SP_ELICIT]
    add     x9, x9, #1
    str     x9, [x0, #SP_ELICIT]
    ldr     x9, [x27, #ST_NOW]
    str     x9, [x0, #SP_LAST_ELICIT]
    mov     x0, x19
    add     x1, x27, #ST_NOW
    bl      quic_set_loss_timer
2:  LEAVE   RECORD_AT_LOCALS + SPACE_PTR_LOCALS + COPY_LOCALS
END_FUNCTION quic_record_sent

/*
 * quic_record_gone(record, acked): a live record leaves: bytes in flight, the
 * ack-eliciting count and its frame refs follow (quic_ref_acked or
 * quic_ref_lost).
 */
LOCAL_FUNCTION quic_record_gone
    ENTER   SPACE_PTR_LOCALS
    mov     x20, x0
    mov     x21, x1
    ldr     x22, [x20, #SR_INFO]
    bic     x9, x22, #(SRF_LIVE << 24)
    str     x9, [x20, #SR_INFO]
    lsr     x23, x22, #24
    and     x23, x23, #0xFF                 /* flags */
    tst     x23, #SRF_FLIGHT
    b.eq    1f
    and     x9, x22, #0xFFFF
    ldr     x10, [x19, #C_IN_FLIGHT]
    subs    x10, x10, x9
    csel    x10, xzr, x10, lo
    str     x10, [x19, #C_IN_FLIGHT]
1:  tst     x23, #SRF_ELICIT
    b.eq    2f
    ubfx    x1, x22, #16, #8
    SPACE_PTR 0
    ldr     x9, [x0, #SP_ELICIT]
    subs    x9, x9, #1
    csel    x9, xzr, x9, lo
    str     x9, [x0, #SP_ELICIT]
2:  ubfx    x24, x22, #32, #8               /* the frame refs */
    add     x25, x20, #SR_FRAMES
3:  cbz     x24, 9f
    mov     x0, x25
    ubfx    x1, x22, #16, #8
    cbz     x21, 4f
    bl      quic_ref_acked
    b       5f
4:  bl      quic_ref_lost
5:  add     x25, x25, #16
    sub     x24, x24, #1
    b       3b
9:  LEAVE   SPACE_PTR_LOCALS
END_FUNCTION quic_record_gone

/* quic_ring_tidy(metadata, records) -> status. Scan the retired prefix. */
LOCAL_FUNCTION quic_ring_tidy
    UNWIND_END_PROLOGUE
    ldr     x2, [x0]                          /* capacity */
    ldr     x3, [x0, #8]                      /* head */
    ldr     x4, [x0, #16]                     /* remaining count */
1:  cbz     x4, 3f
    lsl     x5, x3, #7
    add     x5, x1, x5
    ldr     x5, [x5, #SR_INFO]
    ands    x5, x5, #(SRF_LIVE << 24)
    b.ne    3f
    sub     x4, x4, #1
    add     x3, x3, #1
    cmp     x3, x2
    csel    x3, xzr, x3, eq
    b       1b
3:  str     x3, [x0, #8]
    str     x4, [x0, #16]
    mov     x0, #0
    ret
END_FUNCTION quic_ring_tidy

.macro RING_TIDY
    add     x0, x19, #C_SENT_CAP
    ldr     x1, [x19, #C_SENT]
    add     x1, x27, x1
    bl      quic_ring_tidy
.endm

/*
 * quic_drop_space_records(space): every live record of the space leaves
 * without being acknowledged or lost (its keys are gone).
 */
LOCAL_FUNCTION quic_drop_space_records
    ENTER   RECORD_AT_LOCALS + SPACE_PTR_LOCALS
    mov     x20, x0
    mov     x21, #0
1:  ldr     x9, [x19, #C_SENT_COUNT]
    cmp     x21, x9
    b.hs    8f
    mov     x0, x21
    RECORD_PTR
    add     x21, x21, #1
    ldr     x22, [x0, #SR_INFO]
    tst     x22, #(SRF_LIVE << 24)
    b.eq    1b
    ubfx    x9, x22, #16, #8
    cmp     x9, x20
    b.ne    1b
    bic     x9, x22, #(SRF_LIVE << 24)
    str     x9, [x0, #SR_INFO]
    lsr     x9, x22, #24
    tst     x9, #SRF_FLIGHT
    b.eq    1b
    and     x9, x22, #0xFFFF
    ldr     x10, [x19, #C_IN_FLIGHT]
    subs    x10, x10, x9
    csel    x10, xzr, x10, lo
    str     x10, [x19, #C_IN_FLIGHT]
    b       1b
8:  mov     x1, x20
    SPACE_PTR RECORD_AT_LOCALS
    str     xzr, [x0, #SP_ELICIT]
    RING_TIDY
    LEAVE   RECORD_AT_LOCALS + SPACE_PTR_LOCALS
END_FUNCTION quic_drop_space_records

/* ---------------------------------------------------------------- Frame refs */

/* quic_ref_acked(ref, space): a frame of an acknowledged packet. */
LOCAL_FUNCTION quic_ref_acked
    ENTER   0
    mov     x20, x0
    ldrb    w9, [x20]
    cmp     w9, #FR_STREAM
    b.eq    1f
    cmp     w9, #FR_RESET
    b.eq    2f
    b       9f
1:  bl      quic_ref_stream
    cbz     x0, 9f
    ldr     x1, [x20, #8]
    and     x1, x1, #0xFFFFFFFFFFFF
    ldrh    w2, [x20, #14]
    ldrb    w3, [x20, #1]
    and     w3, w3, #1
    bl      quic_stream_acked
    b       9f
2:  bl      quic_ref_stream
    cbz     x0, 9f
    add     x0, x0, #S_FLAGS
    bl      quic_stream_reset_acked
9:  LEAVE   0
END_FUNCTION quic_ref_acked

/* quic_ref_lost(ref, space): a frame of a lost packet goes out again. */
LOCAL_FUNCTION quic_ref_lost
    ENTER   SPACE_PTR_LOCALS
    mov     x20, x0
    mov     x21, x1
    ldrb    w9, [x20]
    cmp     w9, #FR_CRYPTO
    b.ne    1f
    mov     x1, x21
    SPACE_PTR 0
    ldr     x9, [x0, #SP_FLAGS]
    tst     x9, #SPF_DISCARDED
    b.ne    9f
    ldr     x9, [x20, #8]
    and     x9, x9, #0xFFFFFFFFFFFF
    ldr     x10, [x0, #SP_CTX_SENT]
    cmp     x9, x10
    csel    x10, x9, x10, lo
    str     x10, [x0, #SP_CTX_SENT]
    b       9f
1:  cmp     w9, #FR_STREAM
    b.ne    2f
    bl      quic_ref_stream
    cbz     x0, 9f
    ldr     x1, [x20, #8]
    and     x1, x1, #0xFFFFFFFFFFFF
    ldrh    w2, [x20, #14]
    ldrb    w3, [x20, #1]
    and     w3, w3, #1
    bl      quic_stream_lost
    b       9f
2:  mov     x10, #CF_MAX_DATA
    cmp     w9, #FR_MAX_DATA
    b.eq    7f
    mov     x10, #CF_MAX_STREAMS
    cmp     w9, #FR_MAX_STREAMS
    b.eq    7f
    mov     x10, #CF_DONE_FRAME
    cmp     w9, #FR_DONE
    b.eq    7f
    cmp     w9, #FR_RETIRE
    b.ne    3f
    ldr     w10, [x20, #4]
    str     x10, [x19, #C_RETIRE_SEQ]
    b       9f
3:  mov     x11, #SF_MSD
    cmp     w9, #FR_MAX_STREAM_DATA
    b.eq    4f
    mov     x11, #SF_RESET_SEND
    cmp     w9, #FR_RESET
    b.eq    4f
    mov     x11, #SF_STOP_SEND
    cmp     w9, #FR_STOP
    b.ne    9f
4:  mov     x21, x11
    bl      quic_ref_stream
    cbz     x0, 9f
    ldr     x9, [x0, #S_FLAGS]
    orr     x9, x9, x21
    str     x9, [x0, #S_FLAGS]
    b       9f
7:  ldr     x9, [x19, #C_FLAGS]
    orr     x9, x9, x10
    str     x9, [x19, #C_FLAGS]
9:  LEAVE   SPACE_PTR_LOCALS
END_FUNCTION quic_ref_lost

/* quic_ref_stream() -> the live stream of the ref at x20 when its generation matches, or 0. */
LOCAL_FUNCTION quic_ref_stream
    ENTER   STREAM_PTR_LOCALS
    ldr     w9, [x20, #4]
    ldr     x10, [x27, #ST_STREAM_COUNT]
    cmp     x9, x10
    b.hs    8f
    mov     x0, x9
    STREAM_PTR
    ldr     w9, [x0, #S_USED]
    cbz     w9, 8f
    ldr     w9, [x0, #S_GEN]
    ldrh    w10, [x20, #2]
    and     w9, w9, #0xFFFF
    cmp     w9, w10
    b.ne    8f
    b       9f
8:  mov     x0, #0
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
    mov     x20, x0
    mov     x21, x1
    mov     x22, x2
    mov     x23, x3
    mov     x25, #0
    cbz     x22, 9f
    ldr     x9, [x19, #C_FLAGS]
    and     x9, x9, #CF_CWND_UNDERUSED
    str     x9, [sp, #OA_UNDERUSED]
    mov     x1, x20
    SPACE_PTR RECORD_AT_LOCALS, OA_FRAME
    mov     x26, x0
    ldr     x9, [x21, #8]                   /* the largest acknowledged */
    ldr     x10, [x26, #SP_LARGEST_ACKED]
    cmn     x10, #1
    b.ne    10f
    cmp     x20, #SPACE_HANDSHAKE
    b.ne    1f
    ldr     x11, [x19, #C_ROLE]
    cbnz    x11, 1f
    ldr     x11, [x19, #C_FLAGS]
    tbnz    x11, #3, 1f
    orr     x25, x25, #8
    b       1f
10: cmp     x9, x10
    b.ls    2f
1:  str     x9, [x26, #SP_LARGEST_ACKED]
2:  ldr     x9, [x19, #C_SENT]
    cbz     x9, 28f
    ldr     x10, [x19, #C_SENT_CAP]
    add     x9, x9, x10, lsl #7
    add     x9, x27, x9
    ldr     x10, [x9, #QPH_COUNT]
    ldr     x9, [x9, #QPH_OFFSET]
    add     x9, x27, x9
20: cbz     x10, 28f
    ldr     x11, [x9, #QPH_INFO]
    and     x12, x11, #QPH_SPACE_MASK
    cmp     x12, x20
    b.ne    27f
    ldr     x12, [x9, #QPH_PN]
    mov     x13, #0
21: cmp     x13, x22
    b.hs    27f
    add     x14, x21, x13, lsl #4
    ldp     x15, x16, [x14]
    add     x13, x13, #1
    cmp     x12, x15
    b.lo    21b
    cmp     x12, x16
    b.hi    21b
    orr     x11, x11, #QPH_ACKED
    str     x11, [x9, #QPH_INFO]
27: add     x9, x9, #QPH_ENTRY_SIZE
    sub     x10, x10, #1
    b       20b
28: mov     x24, #0
3:  ldr     x9, [x19, #C_SENT_COUNT]
    cmp     x24, x9
    b.hs    6f
    mov     x0, x24
    RECORD_PTR OA_FRAME
    add     x24, x24, #1
    ldr     x9, [x0, #SR_INFO]
    tst     x9, #(SRF_LIVE << 24)
    b.eq    3b
    ubfx    x10, x9, #16, #8
    cmp     x10, x20
    b.ne    3b
    ldr     x10, [x0, #SR_PN]
    mov     x11, #0                         /* is it in a range? */
4:  cmp     x11, x22
    b.hs    3b
    add     x12, x21, x11, lsl #4
    ldp     x13, x14, [x12]
    add     x11, x11, #1
    cmp     x10, x13
    b.lo    4b
    cmp     x10, x14
    b.hi    4b
    orr     x25, x25, #1
    lsr     x12, x9, #24
    tst     x12, #SRF_ELICIT
    b.eq    5f
    orr     x25, x25, #2
5:  ldr     x13, [x21, #8]
    cmp     x10, x13
    b.ne    51f
    orr     x25, x25, #4
    ldr     x13, [x0, #SR_TIME]
    str     x13, [sp, #OA_LARGEST_TIME]
51: tst     x9, #(SRF_FLIGHT << 24)
    b.eq    52f
    orr     x9, x9, #(SRF_ACK_BATCH << 24)
    str     x9, [x0, #SR_INFO]
52: mov     x1, #1
    bl      quic_record_gone
    b       3b
6:  cbz     x25, 9f
    and     x9, x25, #6
    cmp     x9, #6
    b.ne    7f
    ldr     x9, [x27, #ST_NOW]
    ldr     x10, [sp, #OA_LARGEST_TIME]
    cmn     x9, #1
    b.eq    7f
    subs    x9, x9, x10
    b.lo    7f
    mov     x10, x23
    cmp     x20, #SPACE_APP
    csel    x10, x10, xzr, eq
    str     x9, [sp, #OA_RTT_LATEST]
    str     x10, [sp, #OA_RTT_DELAY]
    mov     x0, x19
    add     x1, sp, #OA_RTT_LATEST
    add     x2, sp, #OA_RTT_DELAY
    add     x3, x27, #ST_NOW
    bl      quic_rtt_sample
7:  tbz     x25, #0, 81f
    sub     x9, x19, x27
    stp     x9, x20, [sp, #OA_SAVE]
    mov     x0, x27
    add     x1, sp, #OA_SAVE
    bl      quic_detect_loss
    mov     x24, #0
73: ldr     x9, [x19, #C_SENT_COUNT]
    cmp     x24, x9
    b.hs    77f
    mov     x0, x24
    RECORD_PTR OA_FRAME
    add     x24, x24, #1
    ldr     x9, [x0, #SR_INFO]
    tst     x9, #(SRF_ACK_BATCH << 24)
    b.eq    73b
    bic     x10, x9, #(SRF_ACK_BATCH << 24)
    str     x10, [x0, #SR_INFO]
    ldr     x1, [x0, #SR_TIME]
    and     x2, x9, #0xFFFF
    stp     x1, x2, [sp, #OA_SAVE]
    add     x0, x19, #C_CC_BASE
    add     x1, sp, #OA_SAVE
    add     x2, sp, #(OA_SAVE + 8)
    add     x3, sp, #OA_UNDERUSED
    bl      quic_cc_acked
    b       73b
77: RING_TIDY
78: ldr     x9, [x19, #C_ROLE]
    cbnz    x9, 80f
    ldr     x9, [x19, #C_FLAGS]
    tbnz    x9, #3, 80f
    mov     x1, #SPACE_HANDSHAKE
    SPACE_PTR RECORD_AT_LOCALS, OA_FRAME
    ldr     x9, [x0, #SP_LARGEST_ACKED]
    cmn     x9, #1
    b.eq    81f
80: str     xzr, [x19, #C_PTO_COUNT]
81: mov     x0, x19
    add     x1, x27, #ST_NOW
    bl      quic_set_loss_timer
9:  mov     x0, #QUIC_OK
    LEAVE   RECORD_AT_LOCALS + SPACE_PTR_LOCALS, OA_FRAME
END_FUNCTION quic_on_ack

/* quic_rtt_sample(conn, latest, ack_delay, now) -> status. See docs/reference/recovery.md. */
LOCAL_FUNCTION quic_rtt_sample
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    str     x1, [x0, #C_RTT_LATEST]
    ldr     x9, [x0, #C_RTT_FIRST]
    cmn     x9, #1
    b.ne    1f
    ldr     x9, [x3]
    str     x9, [x0, #C_RTT_FIRST]
    str     x1, [x0, #C_RTT_MIN]
    str     x1, [x0, #C_RTT_SMOOTH]
    lsr     x9, x1, #1
    str     x9, [x0, #C_RTT_VAR]
    b       9f
1:  ldr     x9, [x0, #C_RTT_MIN]
    cmp     x1, x9
    csel    x9, x1, x9, lo
    str     x9, [x0, #C_RTT_MIN]
    ldr     x2, [x2]
    ldr     x10, [x0, #C_FLAGS]
    tst     x10, #CF_CONFIRMED
    b.eq    2f
    ldr     x10, [x0, #C_P_ACK_DELAY]
    cmp     x2, x10
    csel    x2, x2, x10, lo
2:  sub     x10, x1, x9
    cmp     x10, x2                         /* latest - minimum >= delay */
    b.lo    3f
    sub     x1, x1, x2
3:  ldr     x12, [x0, #C_RTT_SMOOTH]
    subs    x13, x12, x1
    cneg    x13, x13, lo                    /* |old smoothed - adjusted| */
    ldr     x14, [x0, #C_RTT_VAR]
    /* floor(((d-1)*a+b)/d) = a - (a/d) + (b/d) - ((b%d) < (a%d)). */
    sub     x15, x14, x14, lsr #2
    add     x15, x15, x13, lsr #2
    and     x14, x14, #3
    and     x13, x13, #3
    cmp     x13, x14
    sbc     x15, x15, xzr
    str     x15, [x0, #C_RTT_VAR]
    sub     x15, x12, x12, lsr #3
    add     x15, x15, x1, lsr #3
    and     x12, x12, #7
    and     x1, x1, #7
    cmp     x1, x12
    sbc     x15, x15, xzr
    str     x15, [x0, #C_RTT_SMOOTH]
9:  mov     x0, #QUIC_OK
    ret
END_FUNCTION quic_rtt_sample

/* Persistent-congestion sweep state, above the record and space lookup words. */
.set DL_HIST, 128
.set DL_REMAIN, 136
.set DL_EARLIEST, 144
.set DL_LAST, 152
.set DL_SPAN, 160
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
    ENTER   16 + SPACE_PTR_LOCALS + DL_PC_LOCALS
    mov     x27, x0
    ldr     x19, [x1, #QDL_CONN]
    add     x19, x27, x19
    ldr     x20, [x1, #QDL_SPACE]
    cmp     x20, #SPACE_APP
    b.hi    8f
    mov     x1, x20
    SPACE_PTR 16
    mov     x21, x0
    mov     x9, #NONE
    str     x9, [x21, #SP_LOSS_TIME]
    ldr     x25, [x21, #SP_LARGEST_ACKED]
    cmn     x25, #1
    b.eq    9f
    ldr     x9, [x19, #C_RTT_LATEST]
    ldr     x10, [x19, #C_RTT_SMOOTH]
    cmp     x9, x10
    csel    x9, x9, x10, hi
    adds    x22, x9, x9, lsr #3
    b.lo    10f
    mov     x22, #NONE
    b       15f
10: mov     x9, #K_GRANULARITY
    cmp     x22, x9
    csel    x22, x22, x9, hi
    ldr     x9, [x27, #ST_NOW]
    subs    x23, x9, x22
    b.hs    13f
15: mov     x23, #NONE
13: mov     x26, #0
    mov     x24, #0
    stp     xzr, xzr, [sp, #DL_EARLIEST]
    str     xzr, [sp, #DL_SPAN]
    ldr     x9, [x19, #C_SENT_COUNT]
    cbz     x9, 5f
    ldr     x9, [x19, #C_SENT_CAP]
    ldr     x10, [x19, #C_SENT]
    add     x9, x10, x9, lsl #7
    add     x9, x27, x9
    ldr     x10, [x9, #QPH_COUNT]
    ldr     x9, [x9, #QPH_OFFSET]
    add     x9, x27, x9
    stp     x9, x10, [sp, #DL_HIST]
1:  ldr     x9, [x19, #C_SENT_COUNT]
    cmp     x24, x9
    b.hs    5f
    mov     x0, x24
    RECORD_PTR
    add     x24, x24, #1
    ldr     x9, [x0, #SR_INFO]
    tst     x9, #(SRF_LIVE << 24)
    b.eq    1b
    ubfx    x10, x9, #16, #8
    cmp     x10, x20
    b.ne    1b
    ldr     x10, [x0, #SR_PN]
    cmp     x10, x25
    b.hi    1b
    ldr     x11, [x0, #SR_TIME]
    sub     x12, x25, x10
    cmp     x12, #K_PACKET_THRESHOLD
    b.hs    2f
    cmn     x23, #1
    b.eq    14f
    cmp     x11, x23
    b.ls    2f
14: adds    x11, x11, x22
    b.hs    1b
    ldr     x12, [x21, #SP_LOSS_TIME]
    cmp     x11, x12
    csel    x12, x11, x12, lo
    str     x12, [x21, #SP_LOSS_TIME]
    b       1b
2:  lsr     x12, x9, #24                    /* lost */
    tst     x12, #SRF_FLIGHT
    b.eq    21f
    cmp     x11, x26
    csel    x26, x11, x26, hi
21: tst     x12, #SRF_ELICIT
    b.eq    3f
    ldr     x9, [x19, #C_RTT_FIRST]
    cmp     x11, x9
    b.ls    3f
    ldp     x9, x10, [sp, #DL_HIST]
    mov     x12, #0                        /* no crossed ACK barrier */
22: cbz     x10, 24f
    ldr     x13, [x9, #QPH_TIME]
    cmp     x13, x11
    b.hs    24f
    ldr     x14, [x9, #QPH_INFO]
    tst     x14, #QPH_ACKED
    csel    x12, x12, x13, eq
    add     x9, x9, #QPH_ENTRY_SIZE
    sub     x10, x10, #1
    b       22b
24: stp     x9, x10, [sp, #DL_HIST]
    ldr     x9, [sp, #DL_EARLIEST]
    cbz     x9, 25f
    cbz     x12, 26f
    ldr     x9, [sp, #DL_LAST]
    cmp     x12, x9
    b.eq    26f
25: mov     x9, x11
26: stp     x9, x11, [sp, #DL_EARLIEST]
    sub     x11, x11, x9
    ldr     x10, [sp, #DL_SPAN]
    cmp     x11, x10
    csel    x10, x11, x10, hi
    str     x10, [sp, #DL_SPAN]
3:  mov     x1, #0
    bl      quic_record_gone
    b       1b
5:  cbz     x26, 6f
    str     x26, [sp, #96]
    mov     x0, x19
    add     x1, sp, #96
    add     x2, x27, #ST_NOW
    bl      quic_cc_lost
6:  ldr     x9, [sp, #DL_SPAN]
    cbz     x9, 9f
    mov     x0, x19
    add     x1, sp, #DL_SPAN
    bl      quic_persistent_congestion
9:  mov     x0, #QUIC_OK
    b       7f
8:  mov     x0, #QUIC_INVALID_ARGUMENT
7:  LEAVE   16 + SPACE_PTR_LOCALS + DL_PC_LOCALS
END_FUNCTION quic_detect_loss

/* ---------------------------------------------------------------- Congestion control (NewReno) */

/* quic_cc_acked(cc, sent_time, size, window_underused) -> status. See docs/reference/recovery.md. */
LOCAL_FUNCTION quic_cc_acked
    UNWIND_END_PROLOGUE
    ldr     x3, [x3]
    cbz     x3, 7f
    mov     x0, #QUIC_OK
    ret
7:  ldr     x1, [x1]
    ldr     x3, [x0, #CC_RECOVERY]
    cmp     x1, x3
    b.ls    9f
    ldr     x2, [x2]
    ldr     x3, [x0, #CC_CWND]
    ldr     x4, [x0, #CC_SSTHRESH]
    cmp     x3, x4
    b.lo    2f
    cbz     x3, 8f
    mov     x4, #MAX_DATAGRAM
    umulh   x5, x2, x4
    cbnz    x5, 8f
    mul     x2, x2, x4
    mov     x4, #64
    mov     x5, #0
    /* Extract the quotient from the most significant bit down. */
1:  sub     x4, x4, #1
    lsl     x5, x5, #1
    lsr     x6, x2, x4
    cmp     x6, x3
    b.lo    3f
    lsl     x6, x3, x4
    sub     x2, x2, x6
    add     x5, x5, #1
3:  cbnz    x4, 1b
    mov     x2, x5
2:  adds    x3, x3, x2
    b.cs    8f
    str     x3, [x0, #CC_CWND]
9:  mov     x0, #QUIC_OK
    ret
8:  mov     x0, #QUIC_INVALID_ARGUMENT
    ret
END_FUNCTION quic_cc_acked

/* quic_cc_lost(conn, sent_time, now) -> status. See docs/reference/recovery.md. */
LOCAL_FUNCTION quic_cc_lost
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    ldr     x4, [x0, #C_RECOVERY]
    cmp     x3, x4
    b.ls    9f
    ldr     x3, [x2]
    str     x3, [x0, #C_RECOVERY]
    ldr     x3, [x0, #C_CWND]
    lsr     x3, x3, #1
    str     x3, [x0, #C_SSTHRESH]
    mov     x4, #MINIMUM_WINDOW
    cmp     x3, x4
    b.hs    1f
    mov     x3, #MINIMUM_WINDOW
1:  str     x3, [x0, #C_CWND]
9:  mov     x0, #QUIC_OK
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
 * x20 index, x21 the earliest time, x22 the space record.
 */
LOCAL_FUNCTION quic_set_loss_timer
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, 80
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, 80
    UNWIND_END_PROLOGUE
    mov     x19, x0
    str     x1, [sp, #64]
    mov     x21, #NONE
    mov     x20, #0
1:  mov     x1, x20
    str     x1, [sp, #48]
    add     x0, sp, #48
    add     x1, sp, #56
    bl      quic_space
    ldr     x0, [sp, #56]
    add     x0, x19, x0
    ldr     x9, [x0, #SP_LOSS_TIME]
    cmp     x9, x21
    csel    x21, x9, x21, lo
    add     x20, x20, #1
    cmp     x20, #3
    b.lo    1b
    cmn     x21, #1
    b.ne    8f
    ldr     x9, [x19, #C_STATE]
    cmp     x9, #CS_CLOSING
    b.hs    8f
    ldr     x9, [x19, #C_ROLE]
    cbz     x9, 12f
    ldr     x9, [x19, #C_FLAGS]
    tbnz    x9, #5, 12f                    /* CF_VALIDATED */
    /* PTO requires the credit for a datagram accepted by quic_conn_output. */
    ldr     x9, [x19, #C_RX_BYTES]
    mov     x10, #3
    mul     x11, x9, x10
    umulh   x12, x9, x10
    ldr     x10, [x19, #C_TX_BYTES]
    adds    x10, x10, #MAX_DATAGRAM
    cset    x13, cs
    cmp     x11, x10
    sbcs    xzr, x12, x13
    b.lo    8f
12: mov     x20, #0
2:  mov     x1, x20
    str     x1, [sp, #48]
    add     x0, sp, #48
    add     x1, sp, #56
    bl      quic_space
    ldr     x0, [sp, #56]
    add     x0, x19, x0
    mov     x22, x0
    ldr     x9, [x22, #SP_ELICIT]
    cbz     x9, 3f
    cmp     x20, #SPACE_APP
    b.ne    21f
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_CONFIRMED
    b.eq    3f
21: mov     x0, x19
    mov     x1, x20
    str     x1, [sp, #48]
    add     x1, sp, #48
    add     x2, sp, #56
    bl      quic_pto_period
    cbnz    x0, 91f
    ldr     x0, [sp, #56]
    b       92f
91: mov     x0, #NONE
92:
    ldr     x9, [x22, #SP_LAST_ELICIT]
    PTO_DEADLINE x9
    cmp     x9, x21
    csel    x21, x9, x21, lo
3:  add     x20, x20, #1
    cmp     x20, #3
    b.lo    2b
    cmn     x21, #1
    b.ne    8f
    ldr     x9, [x22, #SP_ELICIT]           /* unconfirmed Application flight cannot trigger a probe */
    cbnz    x9, 8f
    ldr     x9, [x19, #C_ROLE]              /* the anti-deadlock probe of a client */
    cbnz    x9, 8f
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_CONFIRMED
    b.ne    8f
    ldr     x9, [x19, #(C_SPACES + SP_SIZE * SPACE_HANDSHAKE + SP_LARGEST_ACKED)]
    cmn     x9, #1
    b.ne    8f
    mov     x0, x19
    mov     x1, #SPACE_INITIAL
    str     x1, [sp, #48]
    add     x1, sp, #48
    add     x2, sp, #56
    bl      quic_pto_period
    cbnz    x0, 91f
    ldr     x0, [sp, #56]
    b       92f
91: mov     x0, #NONE
92:
    ldr     x9, [sp, #64]
    ldr     x9, [x9]
    PTO_DEADLINE x9
    mov     x21, x9
8:  str     x21, [x19, #C_LOSS_AT]
    mov     x0, #QUIC_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_set_loss_timer

/*
 * quic_on_loss_timer(): the loss detection timer fired: loss detection in the
 * space of the earliest loss time, or a probe timeout: the space of the
 * earliest probe sends an ack-eliciting probe, with its unacknowledged CRYPTO
 * data again, and the backoff doubles (RFC 9002 section 6.2.4).
 * x20 index, x21 the earliest, x22 its space, x23 the space record.
 */
LOCAL_FUNCTION quic_on_loss_timer
    ENTER   16 + SPACE_PTR_LOCALS
    mov     x21, #NONE
    mov     x22, #0
    mov     x20, #0
1:  mov     x1, x20
    SPACE_PTR 16
    ldr     x9, [x0, #SP_LOSS_TIME]
    cmp     x9, x21
    b.hs    2f
    mov     x21, x9
    mov     x22, x20
2:  add     x20, x20, #1
    cmp     x20, #3
    b.lo    1b
    cmn     x21, #1
    b.eq    3f
    sub     x9, x19, x27
    stp     x9, x22, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    bl      quic_detect_loss
    RING_TIDY
    mov     x0, x19
    add     x1, x27, #ST_NOW
    bl      quic_set_loss_timer
    b       9f
3:  mov     x22, #NONE                      /* PTO: the space whose probe is earliest */
    mov     x20, #0
4:  mov     x1, x20
    SPACE_PTR 16
    mov     x23, x0
    ldr     x9, [x23, #SP_ELICIT]
    cbz     x9, 5f
    cmp     x20, #SPACE_APP
    b.ne    41f
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_CONFIRMED
    b.eq    5f
41: mov     x0, x19
    mov     x1, x20
    PTO_PERIOD x1
    ldr     x9, [x23, #SP_LAST_ELICIT]
    PTO_DEADLINE x9
    cmp     x9, x21
    b.hs    5f
    mov     x21, x9
    mov     x22, x20
5:  add     x20, x20, #1
    cmp     x20, #3
    b.lo    4b
    cmn     x22, #1
    b.ne    6f
    mov     x22, #SPACE_INITIAL             /* the anti-deadlock probe: Handshake when its keys exist */
    mov     x1, #SPACE_HANDSHAKE
    SPACE_PTR 16
    ldr     x9, [x0, #SP_FLAGS]
    tst     x9, #SPF_TX
    b.eq    6f
    tst     x9, #SPF_DISCARDED
    b.ne    6f
    mov     x22, #SPACE_HANDSHAKE
6:  mov     x1, x22
    SPACE_PTR 16
    mov     x23, x0
    ldr     x9, [x23, #SP_FLAGS]
    orr     x9, x9, #SPF_PROBE
    str     x9, [x23, #SP_FLAGS]
    cmp     x22, #SPACE_APP
    b.eq    7f
    mov     x0, x22                         /* CRYPTO data not yet acknowledged goes out again */
    bl      quic_crypto_unacked
    ldr     x9, [x23, #SP_CTX_SENT]
    cmp     x0, x9
    csel    x9, x0, x9, lo
    str     x9, [x23, #SP_CTX_SENT]
7:  ldr     x9, [x19, #C_PTO_COUNT]
    add     x9, x9, #1
    str     x9, [x19, #C_PTO_COUNT]
    mov     x0, x19
    add     x1, x27, #ST_NOW
    bl      quic_set_loss_timer
9:  LEAVE   16 + SPACE_PTR_LOCALS
END_FUNCTION quic_on_loss_timer

/*
 * quic_crypto_unacked(space) -> the smallest CRYPTO offset in a live record of
 * the space; SP_CTX_SENT when there is none.
 * x20 space, x21 index, x22 the result.
 */
LOCAL_FUNCTION quic_crypto_unacked
    ENTER   RECORD_AT_LOCALS + SPACE_PTR_LOCALS
    mov     x20, x0
    mov     x1, x20
    SPACE_PTR RECORD_AT_LOCALS
    ldr     x22, [x0, #SP_CTX_SENT]
    mov     x21, #0
1:  ldr     x9, [x19, #C_SENT_COUNT]
    cmp     x21, x9
    b.hs    8f
    mov     x0, x21
    RECORD_PTR
    add     x21, x21, #1
    ldr     x9, [x0, #SR_INFO]
    tst     x9, #(SRF_LIVE << 24)
    b.eq    1b
    ubfx    x10, x9, #16, #8
    cmp     x10, x20
    b.ne    1b
    ubfx    x11, x9, #32, #8
    add     x12, x0, #SR_FRAMES
2:  cbz     x11, 1b
    ldrb    w13, [x12]
    cmp     w13, #FR_CRYPTO
    b.ne    3f
    ldr     x13, [x12, #8]
    and     x13, x13, #0xFFFFFFFFFFFF
    cmp     x13, x22
    csel    x22, x13, x22, lo
3:  add     x12, x12, #16
    sub     x11, x11, #1
    b       2b
8:  mov     x0, x22
    LEAVE   RECORD_AT_LOCALS + SPACE_PTR_LOCALS
END_FUNCTION quic_crypto_unacked

/* quic_persistent_congestion(conn, span) -> status. See docs/reference/recovery.md. */
LOCAL_FUNCTION quic_persistent_congestion
    UNWIND_END_PROLOGUE
    ldr     x2, [x0, #C_RTT_VAR]
    lsr     x3, x2, #62
    cbnz    x3, 9f
    lsl     x2, x2, #2
    mov     x3, #K_GRANULARITY
    cmp     x2, x3
    csel    x2, x2, x3, hs
    ldr     x3, [x0, #C_RTT_SMOOTH]
    adds    x2, x2, x3
    b.hs    9f
    ldr     x3, [x0, #C_P_ACK_DELAY]
    adds    x2, x2, x3
    b.hs    9f
    /* Any overflow makes the duration too large for the unsigned span. */
    adds    x3, x2, x2
    b.hs    9f
    adds    x2, x3, x2
    b.hs    9f
    ldr     x3, [x1]
    cmp     x2, x3
    b.hs    9f
    ldr     x2, [x0, #C_RTT_LATEST]
    mov     x3, #MINIMUM_WINDOW
    str     x3, [x0, #C_CWND]
    str     xzr, [x0, #C_RECOVERY]
    str     x2, [x0, #C_RTT_MIN]
9:  mov     x0, #0
    ret
END_FUNCTION quic_persistent_congestion

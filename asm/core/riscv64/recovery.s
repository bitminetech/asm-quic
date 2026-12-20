/*
 * Loss detection and congestion control of RFC 9002: the ring of sent
 * packets, acknowledgements and RTT samples, the packet and time thresholds,
 * the probe timeout, and NewReno. Also the packet numbers received, for ACK
 * frames. s1 the implicit connection for helpers that use it.
 */

.set K_PACKET_THRESHOLD, 3
.set K_GRANULARITY, 1000                /* 1 ms */

/* ---------------------------------------------------------------- Packet numbers received */

/*
 * quic_recv_pn(space, pn, seen) -> status. On success, write a u64
 * duplicate flag and record any newly received packet number that fits
 * among the largest SP_MAX_RANGES ranges.
 */
LOCAL_FUNCTION quic_recv_pn
    ENTER   16
    mv      s3, a0
    ld      s4, 0(a1)
    mv      s8, a2                         # seen output
    addi    s5, s3, SP_RANGES
    ld      s6, SP_NRANGES(s3)
    li      t0, SP_MAX_RANGES
    bltu    t0, s6, 91f
    li      s7, 0                           # index
1:  bgeu    s7, s6, 6f                      # below every range: a new last range
    slli    t0, s7, 4
    add     t0, s5, t0
    ld      t1, 0(t0)                       # smallest
    ld      t2, 8(t0)                       # largest
    bltu    t2, s4, 2f
    bgeu    s4, t1, 90f                     # inside: a duplicate
    addi    t3, t1, -1
    bne     s4, t3, 3f
    sd      s4, 0(t0)                       # just below: the range grows down
    addi    t4, s7, 1                       # joins the next range
    bgeu    t4, s6, 80f
    ld      t5, 16(t0)
    ld      t6, 24(t0)
    addi    t6, t6, 1
    bne     t6, s4, 80f
    sd      t5, 0(t0)
    mv      a0, s3
    sd      t4, FL(sp)
    addi    a1, sp, FL
    call    quic_range_remove
    j       80f
3:  addi    s7, s7, 1
    j       1b
2:  addi    t3, t2, 1                       # above this range
    bne     s4, t3, 5f
    sd      s4, 8(t0)                       # just above: grows up; it cannot touch the range before
    j       80f
5:  mv      t4, s7
    j       7f
6:  mv      t4, s6
7:  sd      t4, FL(sp)
    sd      s4, (FL + 8)(sp)
    mv      a0, s3
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_range_insert
80: sd      zero, 0(s8)
    j       8f
90: li      t0, 1
    sd      t0, 0(s8)
8:  li      a0, 0
    j       9f
91: li      a0, QUIC_INVALID_ARGUMENT
9:  LEAVE   16
END_FUNCTION quic_recv_pn

/* quic_range_insert(space, index, pn) -> status: insert [*pn, *pn] at *index. */
LOCAL_FUNCTION quic_range_insert
    UNWIND_END_PROLOGUE
    ld      a3, SP_NRANGES(a0)
    ld      a1, 0(a1)
    li      a4, SP_MAX_RANGES
    bltu    a4, a3, 4f
    bltu    a3, a1, 4f
    beq     a1, a4, 5f
    bltu    a3, a4, 1f
    addi    a3, a3, -1
1:  ld      a2, 0(a2)
    addi    a4, a0, SP_RANGES
    mv      a5, a3
2:  bgeu    a1, a5, 3f
    slli    a6, a5, 4
    add     a6, a4, a6
    ld      a7, -16(a6)
    ld      t0, -8(a6)
    sd      a7, 0(a6)
    sd      t0, 8(a6)
    addi    a5, a5, -1
    j       2b
3:  slli    a6, a1, 4
    add     a6, a4, a6
    sd      a2, 0(a6)
    sd      a2, 8(a6)
    addi    a3, a3, 1
    sd      a3, SP_NRANGES(a0)
5:  li      a0, 0
    ret
4:  li      a0, QUIC_INVALID_ARGUMENT
    ret
END_FUNCTION quic_range_insert

/* quic_range_remove(space, index) -> status: remove the range at *index. */
LOCAL_FUNCTION quic_range_remove
    UNWIND_END_PROLOGUE
    ld      a2, SP_NRANGES(a0)
    ld      a1, 0(a1)
    li      a3, SP_MAX_RANGES
    bltu    a3, a2, 3f
    bgeu    a1, a2, 3f
    addi    a3, a0, SP_RANGES
1:  addi    a4, a1, 1
    bgeu    a4, a2, 2f
    slli    a5, a4, 4
    add     a5, a3, a5
    ld      a6, 0(a5)
    ld      a7, 8(a5)
    sd      a6, -16(a5)
    sd      a7, -8(a5)
    mv      a1, a4
    j       1b
2:  addi    a2, a2, -1
    sd      a2, SP_NRANGES(a0)
    li      a0, 0
    ret
3:  li      a0, QUIC_INVALID_ARGUMENT
    ret
END_FUNCTION quic_range_remove

/* ---------------------------------------------------------------- The ring of sent packets */

/* quic_ring_free(connection, out): write 1 when the ring has room. A leaf. */
LOCAL_FUNCTION quic_ring_free
    UNWIND_END_PROLOGUE
    addi    a2, a0, 2047
    ld      a3, (C_SENT_COUNT - 2047)(a2)
    ld      a4, (C_SENT_CAP - 2047)(a2)
    sltu    a3, a3, a4
    sd      a3, 0(a1)
    li      a0, 0
    ret
END_FUNCTION quic_ring_free

/* quic_record_at(connection, index, offset): map an index below capacity
 * to a state-relative byte offset. The head is below capacity too, so the
 * sum wraps at most once. A leaf.
 */
LOCAL_FUNCTION quic_record_at
    UNWIND_END_PROLOGUE
    addi    a3, a0, 2047
    ld      a4, (C_SENT_HEAD - 2047)(a3)
    ld      a5, 0(a1)
    add     a4, a4, a5
    ld      a5, (C_SENT_CAP - 2047)(a3)
    sltu    a6, a4, a5
    addi    a6, a6, -1
    and     a5, a5, a6
    sub     a4, a4, a5
    slli    a4, a4, 7
    ld      a5, (C_SENT - 2047)(a3)
    add     a4, a5, a4
    sd      a4, 0(a2)
    li      a0, 0
    ret
END_FUNCTION quic_record_at

/* Borrow two distinct words from the caller's locals. All calls supply a
 * valid index, for which the status is always zero. Recover the pointer
 * using the caller's state base.
 */
.set RECORD_AT_LOCALS, 16
.macro RECORD_PTR extra=0
    sd      a0, (FL + \extra)(sp)
    mv      a0, s1
    addi    a1, sp, (FL + \extra)
    addi    a2, sp, (FL + 8 + \extra)
    call    quic_record_at
    ld      a0, (FL + 8 + \extra)(sp)
    add     a0, s9, a0
.endm

/* quic_record_sent(state, request): append to the reserved ring slot.
 * The request has no pointers. Borrow the connection count as the index.
 */
LOCAL_FUNCTION quic_record_sent
    ENTER   16
    mv      s1, a0
    mv      s2, a1
    ld      t0, QRS_CONN(s2)
    add     s3, s1, t0
    mv      a0, s3
    li      a1, C_SENT_COUNT
    add     a1, s3, a1
    addi    a2, sp, 112
    call    quic_record_at
    ld      t0, 112(sp)
    add     t1, s1, t0
    LDX     t0, s3, C_SENT_COUNT
    addi    t0, t0, 1
    SDX     t0, s3, C_SENT_COUNT
    ld      t0, QRS_PN(s2)
    sd      t0, SR_PN(t1)
    ld      t0, ST_NOW(s1)
    sd      t0, SR_TIME(t1)
    ld      s4, QRS_FLAGS(s2)
    ld      t2, QRS_COUNT(s2)
    ld      t3, QRS_SPACE(s2)
    ld      t4, QRS_BYTES(s2)
    slli    t0, t2, 8
    add     t0, t0, s4
    addi    t0, t0, SRF_LIVE
    slli    t0, t0, 8
    add     t0, t0, t3
    slli    t0, t0, 16
    add     t0, t0, t4
    sd      t0, SR_INFO(t1)
    addi    a0, t1, SR_FRAMES
    addi    a1, s2, QRS_REFS
    slli    t0, t2, 4
    sd      t0, 120(sp)
    addi    a2, sp, 120
    call    quic_copy
    andi    t0, s4, SRF_FLIGHT
    beqz    t0, 1f
    LDX     t0, s3, C_IN_FLIGHT
    ld      t1, QRS_BYTES(s2)
    add     t0, t0, t1
    SDX     t0, s3, C_IN_FLIGHT
1:  andi    t0, s4, SRF_ELICIT
    beqz    t0, 2f
    addi    a0, s2, QRS_SPACE
    addi    a1, sp, 112
    call    quic_space
    ld      t0, 112(sp)
    add     t1, s3, t0
    ld      t0, SP_ELICIT(t1)
    addi    t0, t0, 1
    sd      t0, SP_ELICIT(t1)
    ld      t0, ST_NOW(s1)
    sd      t0, SP_LAST_ELICIT(t1)
    mv      a0, s3
    addi    a1, s1, ST_NOW
    call    quic_set_loss_timer
2:  li      a0, QUIC_OK
    LEAVE   16
END_FUNCTION quic_record_sent

/* Keep the following linked recovery entries at their registered offsets. */
.space 64

/*
 * quic_record_gone(state, request): retire a live sent-ring record, update
 * flight accounting and process its frame references in order.
 */
LOCAL_FUNCTION quic_record_gone
    ENTER   32
    mv      s9, a0
    ld      s1, QRG_CONN(a1)
    ld      s2, QRG_RECORD(a1)
    ld      s3, QRG_ACKED(a1)
    add     s1, s9, s1
    add     s2, s9, s2
    ld      s4, SR_INFO(s2)
    li      t0, ~(SRF_LIVE << 24)
    and     t0, s4, t0
    sd      t0, SR_INFO(s2)
    srli    s5, s4, 24
    andi    a0, s5, SRF_FLIGHT
    beqz    a0, 1f
    slli    t0, s4, 48
    srli    t0, t0, 48
    LDX     t2, s1, C_IN_FLIGHT
    sub     t3, t2, t0
    bgeu    t2, t0, 11f
    li      t3, 0
11: SDX     t3, s1, C_IN_FLIGHT
1:  andi    a0, s5, SRF_ELICIT
    beqz    a0, 2f
    srli    a1, s4, 16
    andi    a1, a1, 0xFF
    SPACE_PTR 0
    ld      t0, SP_ELICIT(a0)
    addi    t1, t0, -1
    bnez    t0, 12f
    li      t1, 0
12: sd      t1, SP_ELICIT(a0)
2:  lbu     s6, (SR_INFO + 4)(s2)          # the frame refs
    addi    s7, s2, SR_FRAMES
3:  beqz    s6, 9f
    sub     t0, s7, s9
    sd      t0, (FL + QRL_REF)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    beqz    s3, 4f
    call    quic_ref_acked
    j       5f
4:  sub     a2, s1, s9
    sd      a2, QRL_CONN(a1)
    lbu     a2, (SR_INFO + 2)(s2)
    sd      a2, QRL_SPACE(a1)
    call    quic_ref_lost
5:  addi    s7, s7, 16
    addi    s6, s6, -1
    j       3b
9:  li      a0, QUIC_OK
    LEAVE   32
END_FUNCTION quic_record_gone

/* quic_ring_tidy(metadata, records) -> status. Scan the retired prefix. */
LOCAL_FUNCTION quic_ring_tidy
    UNWIND_END_PROLOGUE
    ld      a2, 0(a0)                        # capacity
    ld      a3, 8(a0)                        # head
    ld      a4, 16(a0)                       # remaining count
1:  beqz    a4, 3f
    slli    a5, a3, 7
    add     a5, a1, a5
    ld      a5, SR_INFO(a5)
    srli    a5, a5, 24
    andi    a5, a5, SRF_LIVE
    bnez    a5, 3f
    addi    a4, a4, -1
    addi    a3, a3, 1
    bne     a3, a2, 1b
    li      a3, 0
    j       1b
3:  sd      a3, 8(a0)
    sd      a4, 16(a0)
    li      a0, 0
    ret
END_FUNCTION quic_ring_tidy

.macro RING_TIDY state=s9
    LDX     a1, s1, C_SENT
    addi    a0, t6, (C_SENT_CAP - 2047)
    add     a1, \state, a1
    call    quic_ring_tidy
.endm

/* quic_drop_space_records(state, request) -> status. Retire one packet number
 * space without an acknowledgment or loss event. Space and record lookups
 * borrow the same two local words in separate phases.
 */
LOCAL_FUNCTION quic_drop_space_records
    ENTER   RECORD_AT_LOCALS
    mv      s9, a0
    ld      s1, QDS_CONN(a1)
    add     s1, s9, s1
    ld      s2, QDS_SPACE(a1)
    li      s3, 0
1:  LDX     t0, s1, C_SENT_COUNT
    bgeu    s3, t0, 8f
    mv      a0, s3
    RECORD_PTR
    addi    s3, s3, 1
    ld      s4, SR_INFO(a0)
    li      t1, (SRF_LIVE << 24)
    and     t0, s4, t1
    beqz    t0, 1b
    srli    t0, s4, 16
    andi    t0, t0, 0xFF
    bne     t0, s2, 1b
    mv      t0, s4
    BICV    t0, (SRF_LIVE << 24)
    sd      t0, SR_INFO(a0)
    srli    t0, s4, 24
    andi    t0, t0, SRF_FLIGHT
    beqz    t0, 1b
    li      t1, 0xFFFF
    and     t0, s4, t1
    LDX     t2, s1, C_IN_FLIGHT
    sub     t3, t2, t0
    bgeu    t2, t0, 2f
    li      t3, 0
2:  SDX     t3, s1, C_IN_FLIGHT
    j       1b
8:  mv      a1, s2
    SPACE_PTR 0
    sd      zero, SP_ELICIT(a0)
    LDX     t0, s1, C_SENT_COUNT
    beqz    t0, 9f
    RING_TIDY
9:  li      a0, QUIC_OK
    LEAVE   RECORD_AT_LOCALS
END_FUNCTION quic_drop_space_records

/* ---------------------------------------------------------------- Frame refs */

/* quic_ref_acked(state, ref_offset) -> status. The lookup writes the
 * stream offset directly into the first word of the ACK request. */
LOCAL_FUNCTION quic_ref_acked
    ENTER   0, 0, 2
    mv      s1, a0
    ld      s0, 0(a1)
    add     s0, s0, s1
    lbu     t0, 0(s0)
    li      t1, FR_STREAM
    beq     t0, t1, 1f
    li      t1, FR_RESET
    bne     t0, t1, 9f
1:  addi    a2, sp, 80
    call    quic_ref_stream
    ld      a0, 80(sp)
    beqz    a0, 9f
    lbu     t0, 0(s0)
    li      t1, FR_RESET
    beq     t0, t1, 2f
    ld      a1, 8(s0)
    slli    a1, a1, 16
    srli    a1, a1, 16
    lhu     a2, 14(s0)
    lbu     a3, 1(s0)
    andi    a3, a3, 1
    sd      a1, (80 + QSA_START)(sp)
    sd      a2, (80 + QSA_LENGTH)(sp)
    sd      a3, (80 + QSA_FIN)(sp)
    mv      a0, s1
    addi    a1, sp, (80)
    call    quic_stream_acked
    j       9f
2:  add     a0, s1, a0
    addi    a0, a0, S_FLAGS
    call    quic_stream_reset_acked
9:  li      a0, QUIC_OK
    LEAVE   0, 0, 2
END_FUNCTION quic_ref_acked
.space 16  /* retain the placement of downstream linked functions */

/* quic_ref_lost(state, request) -> status. A zero mask selects STREAM.
 * All stream references share the same generation check. */
LOCAL_FUNCTION quic_ref_lost
    ENTER   0, 0, 2
    mv      s1, a0
    ld      s0, QRL_REF(a1)
    add     s0, s0, s1
    ld      s2, QRL_CONN(a1)
    add     s2, s2, s1
    lbu     t0, 0(s0)
    li      s3, 0
    li      t1, FR_STREAM
    beq     t0, t1, 4f
    li      t1, FR_CRYPTO
    bne     t0, t1, 1f
    addi    a0, a1, QRL_SPACE
    addi    a1, sp, 80
    call    quic_space
    ld      a0, 80(sp)
    add     a0, a0, s2
    ld      t0, SP_FLAGS(a0)
    andi    t0, t0, SPF_DISCARDED
    bnez    t0, 9f
    ld      t0, 8(s0)
    slli    t0, t0, 16
    srli    t0, t0, 16
    ld      t1, SP_CTX_SENT(a0)
    bgeu    t0, t1, 9f
    sd      t0, SP_CTX_SENT(a0)
    j       9f
1:  li      t1, CF_MAX_DATA
    li      t2, FR_MAX_DATA
    beq     t0, t2, 7f
    li      t1, CF_MAX_STREAMS
    li      t2, FR_MAX_STREAMS
    beq     t0, t2, 7f
    li      t1, CF_DONE_FRAME
    li      t2, FR_DONE
    beq     t0, t2, 7f
    li      t2, FR_RETIRE
    bne     t0, t2, 3f
    ld      t1, 8(s0)
    sd      t1, C_RETIRE_SEQ(s2)
    j       9f
3:  li      s3, SF_MSD
    li      t3, FR_MAX_STREAM_DATA
    beq     t0, t3, 4f
    li      s3, SF_RESET_SEND
    li      t3, FR_RESET
    beq     t0, t3, 4f
    li      s3, SF_STOP_SEND
    li      t3, FR_STOP
    bne     t0, t3, 9f
4:  addi    a2, sp, 80
    call    quic_ref_stream
    ld      a0, 80(sp)
    beqz    a0, 9f
    add     a0, a0, s1
    bnez    s3, 6f
    ld      a1, 8(s0)
    slli    a1, a1, 16
    srli    a1, a1, 16
    lhu     a2, 14(s0)
    add     a2, a2, a1
    lbu     a3, 1(s0)
    andi    a3, a3, 1
    sd      a1, (80 + QSL_START)(sp)
    sd      a2, (80 + QSL_END)(sp)
    sd      a3, (80 + QSL_FIN)(sp)
    addi    a1, sp, 80
    call    quic_stream_lost
    j       9f
6:  ld      a4, S_FLAGS(a0)
    or      a4, a4, s3
    sd      a4, S_FLAGS(a0)
    j       9f
7:  ld      a4, C_FLAGS(s2)
    or      a4, a4, t1
    sd      a4, C_FLAGS(s2)
9:  li      a0, QUIC_OK
    LEAVE   0, 0, 2
END_FUNCTION quic_ref_lost
.space 32  /* retain the placement of downstream linked functions */

/* The frame ref and stream result are state-relative. See recovery.md. */
LOCAL_FUNCTION quic_ref_stream
    ld      a1, 0(a1)
    add     a1, a0, a1
    lwu     t0, 4(a1)
    ld      t1, ST_STREAM_COUNT(a0)
    bgeu    t0, t1, 8f
    ld      t1, ST_STREAM_OFF(a0)
    li      t2, S_SIZE
    mul     t2, t0, t2
    add     t1, t1, t2
    add     t2, a0, t1
    lwu     t0, S_USED(t2)
    beqz    t0, 8f
    lhu     t0, S_GEN(t2)
    lhu     t2, 2(a1)
    beq     t0, t2, 9f
8:  li      t1, 0
9:  sd      t1, 0(a2)
    li      a0, QUIC_OK
    ret
END_FUNCTION quic_ref_stream

/* ---------------------------------------------------------------- Acknowledgements */

/*
 * quic_on_ack(state, request, ranges): accepted ACK with connection offset,
 * space, range count and delay in request. Ranges are largest first. The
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
    mv      s9, a0
    ld      s1, QOA_CONN(a1)
    add     s1, s9, s1
    ld      s2, QOA_SPACE(a1)
    mv      s3, a2
    ld      s4, QOA_COUNT(a1)
    ld      s5, QOA_DELAY(a1)
    li      s7, 0
    beqz    s4, 9f
    ld      t0, C_FLAGS(s1)
    li      t1, CF_CWND_UNDERUSED
    and     t0, t0, t1
    sd      t0, (FL + OA_UNDERUSED)(sp)
    mv      a1, s2
    SPACE_PTR RECORD_AT_LOCALS, OA_FRAME
    mv      s8, a0
    ld      t0, 8(s3)                       # the largest acknowledged
    ld      t1, SP_LARGEST_ACKED(s8)
    li      t2, -1
    bne     t1, t2, 10f
    li      t2, SPACE_HANDSHAKE
    bne     s2, t2, 1f
    ld      t2, C_ROLE(s1)
    bnez    t2, 1f
    ld      t2, C_FLAGS(s1)
    andi    t2, t2, CF_CONFIRMED
    bnez    t2, 1f
    ori     s7, s7, 8
    j       1f
10: bgeu    t1, t0, 2f
1:  sd      t0, SP_LARGEST_ACKED(s8)
2:  LDX     t0, s1, C_SENT
    beqz    t0, 28f
    LDX     t1, s1, C_SENT_CAP
    slli    t1, t1, 7
    add     t0, t0, t1
    add     t0, s9, t0
    ld      t1, QPH_COUNT(t0)
    ld      t0, QPH_OFFSET(t0)
    add     t0, s9, t0
20: beqz    t1, 28f
    ld      t2, QPH_INFO(t0)
    andi    t3, t2, QPH_SPACE_MASK
    bne     t3, s2, 27f
    ld      t3, QPH_PN(t0)
    li      t4, 0
21: bgeu    t4, s4, 27f
    slli    t5, t4, 4
    add     t5, s3, t5
    ld      t6, 0(t5)
    addi    t4, t4, 1
    bltu    t3, t6, 21b
    ld      t6, 8(t5)
    bltu    t6, t3, 21b
    # Only fresh, positively non-eliciting history may supply a sample.
    andi    t4, t2, (QPH_ACKED | QPH_NONELICITING)
    li      t5, QPH_NONELICITING
    bne     t4, t5, 26f
    ori     s7, s7, 1
    ld      t4, 8(s3)
    bne     t3, t4, 26f
    ori     s7, s7, 4
    ld      t4, QPH_TIME(t0)
    sd      t4, (FL + OA_LARGEST_TIME)(sp)
26: ori     t2, t2, QPH_ACKED
    sd      t2, QPH_INFO(t0)
27: addi    t0, t0, QPH_ENTRY_SIZE
    addi    t1, t1, -1
    j       20b
28: li      s6, 0
3:  LDX     t0, s1, C_SENT_COUNT
    bgeu    s6, t0, 6f
    mv      a0, s6
    RECORD_PTR OA_FRAME
    addi    s6, s6, 1
    ld      t0, SR_INFO(a0)
    li      t1, (SRF_LIVE << 24)
    and     t1, t0, t1
    beqz    t1, 3b
    srli    t1, t0, 16
    andi    t1, t1, 0xFF
    bne     t1, s2, 3b
    ld      t1, SR_PN(a0)
    li      t2, 0                           # is it in a range?
4:  bgeu    t2, s4, 3b
    slli    t3, t2, 4
    add     t3, s3, t3
    ld      t4, 0(t3)
    ld      t5, 8(t3)
    addi    t2, t2, 1
    bltu    t1, t4, 4b
    bltu    t5, t1, 4b
    ori     s7, s7, 1
    srli    t3, t0, 24
    andi    t3, t3, SRF_ELICIT
    beqz    t3, 5f
    ori     s7, s7, 2
5:  ld      t4, 8(s3)
    bne     t1, t4, 51f
    ori     s7, s7, 4
    ld      t4, SR_TIME(a0)
    sd      t4, (FL + OA_LARGEST_TIME)(sp)
51: li      t1, (SRF_FLIGHT << 24)
    and     t1, t0, t1
    beqz    t1, 52f
    li      t1, (SRF_ACK_BATCH << 24)
    or      t0, t0, t1
    sd      t0, SR_INFO(a0)
52: sub     t0, s1, s9
    sub     a0, a0, s9
    sd      t0, (FL + OA_FRAME + QRG_CONN)(sp)
    sd      a0, (FL + OA_FRAME + QRG_RECORD)(sp)
    li      t1, 1
    sd      t1, (FL + OA_FRAME + QRG_ACKED)(sp)
    mv      a0, s9
    addi    a1, sp, (FL + OA_FRAME)
    call    quic_record_gone
    j       3b
6:  beqz    s7, 9f
    andi    t0, s7, 6
    li      t1, 6
    bne     t0, t1, 7f
    ld      t0, ST_NOW(s9)
    li      t1, NONE
    beq     t0, t1, 7f
    ld      t1, (FL + OA_LARGEST_TIME)(sp)
    bltu    t0, t1, 7f
    sub     t0, t0, t1
    sd      t0, (FL + OA_RTT_LATEST)(sp)
    li      t0, 0
    li      t2, SPACE_APP
    bne     s2, t2, 61f
    mv      t0, s5
61: sd      t0, (FL + OA_RTT_DELAY)(sp)
    mv      a0, s1
    addi    a1, sp, (FL + OA_RTT_LATEST)
    addi    a2, sp, (FL + OA_RTT_DELAY)
    addi    a3, s9, ST_NOW
    call    quic_rtt_sample
7:  andi    t0, s7, 1
    beqz    t0, 81f
    sub     t0, s1, s9
    sd      t0, (FL + OA_SAVE)(sp)
    sd      s2, (FL + OA_SAVE + 8)(sp)
    mv      a0, s9
    addi    a1, sp, (FL + OA_SAVE)
    call    quic_detect_loss
    li      s6, 0
73: LDX     t0, s1, C_SENT_COUNT
    bgeu    s6, t0, 77f
    mv      a0, s6
    RECORD_PTR OA_FRAME
    addi    s6, s6, 1
    ld      t0, SR_INFO(a0)
    li      t1, (SRF_ACK_BATCH << 24)
    and     t2, t0, t1
    beqz    t2, 73b
    not     t1, t1
    and     t1, t0, t1
    sd      t1, SR_INFO(a0)
    ld      a1, SR_TIME(a0)
    li      t2, 0xFFFF
    and     a2, t0, t2
    sd      a1, (FL + OA_SAVE)(sp)
    sd      a2, (FL + OA_SAVE + 8)(sp)
    addi    a0, s1, 2047
    addi    a0, a0, (C_CC_BASE - 2047)
    addi    a1, sp, (FL + OA_SAVE)
    addi    a2, sp, (FL + OA_SAVE + 8)
    addi    a3, sp, (FL + OA_UNDERUSED)
    call    quic_cc_acked
    j       73b
77: RING_TIDY
78: ld      t0, C_ROLE(s1)
    bnez    t0, 80f
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_CONFIRMED
    bnez    t0, 80f
    li      a1, SPACE_HANDSHAKE
    SPACE_PTR RECORD_AT_LOCALS, OA_FRAME
    ld      t0, SP_LARGEST_ACKED(a0)
    li      t1, NONE
    beq     t0, t1, 81f
80: SDX     zero, s1, C_PTO_COUNT
81: mv      a0, s1
    addi    a1, s9, ST_NOW
    call    quic_set_loss_timer
9:  li      a0, QUIC_OK
    LEAVE   RECORD_AT_LOCALS + SPACE_PTR_LOCALS, OA_FRAME
END_FUNCTION quic_on_ack

/* quic_rtt_sample(conn, latest, ack_delay, now) -> status. See docs/reference/recovery.md. */
LOCAL_FUNCTION quic_rtt_sample
    ld      a1, 0(a1)
    li      a4, C_RTT_LATEST
    add     a4, a0, a4
    sd      a1, 0(a4)
    ld      t0, (C_RTT_FIRST - C_RTT_LATEST)(a4)
    li      t1, -1
    bne     t0, t1, 1f
    ld      t0, 0(a3)
    sd      t0, (C_RTT_FIRST - C_RTT_LATEST)(a4)
    sd      a1, (C_RTT_MIN - C_RTT_LATEST)(a4)
    sd      a1, (C_RTT_SMOOTH - C_RTT_LATEST)(a4)
    srli    t0, a1, 1
    sd      t0, (C_RTT_VAR - C_RTT_LATEST)(a4)
    j       9f
1:  ld      t0, (C_RTT_MIN - C_RTT_LATEST)(a4)
    bgeu    a1, t0, 11f
    mv      t0, a1
11: sd      t0, (C_RTT_MIN - C_RTT_LATEST)(a4)
    ld      a2, 0(a2)
    ld      t1, C_FLAGS(a0)
    andi    t1, t1, CF_CONFIRMED
    beqz    t1, 2f
    addi    a3, a0, 2047
    ld      t1, (C_P_ACK_DELAY - 2047)(a3)
    bltu    a2, t1, 2f
    mv      a2, t1
2:  sub     t1, a1, t0
    bltu    t1, a2, 3f                      # latest - minimum < delay
    sub     a1, a1, a2
3:  ld      a5, (C_RTT_SMOOTH - C_RTT_LATEST)(a4)
    sub     a6, a5, a1
    bgeu    a5, a1, 31f
    neg     a6, a6                          # |old smoothed - adjusted|
31: ld      a7, (C_RTT_VAR - C_RTT_LATEST)(a4)
    /* floor(((d-1)*a+b)/d) = a - (a/d) + (b/d) - ((b%d) < (a%d)). */
    srli    t0, a7, 2
    sub     t0, a7, t0
    srli    t1, a6, 2
    add     t0, t0, t1
    andi    a7, a7, 3
    andi    a6, a6, 3
    sltu    t1, a6, a7
    sub     t0, t0, t1
    sd      t0, (C_RTT_VAR - C_RTT_LATEST)(a4)
    srli    t0, a5, 3
    sub     t0, a5, t0
    srli    t1, a1, 3
    add     t0, t0, t1
    andi    a5, a5, 7
    andi    a1, a1, 7
    sltu    t1, a1, a5
    sub     t0, t0, t1
    sd      t0, (C_RTT_SMOOTH - C_RTT_LATEST)(a4)
9:  li      a0, QUIC_OK
    ret
END_FUNCTION quic_rtt_sample

/* Persistent-congestion sweep state, above the record and space lookup words. */
.set DL_HIST, FL + 32
.set DL_REMAIN, FL + 40
.set DL_EARLIEST, FL + 48
.set DL_LAST, FL + 56
.set DL_SPAN, FL + 64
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
    mv      s9, a0
    ld      s1, QDL_CONN(a1)
    add     s1, s9, s1
    ld      s2, QDL_SPACE(a1)
    li      t0, SPACE_APP
    bltu    t0, s2, 8f
    mv      a1, s2
    SPACE_PTR 16
    mv      s3, a0
    li      t0, NONE
    sd      t0, SP_LOSS_TIME(s3)
    ld      s7, SP_LARGEST_ACKED(s3)
    li      t0, -1
    beq     s7, t0, 9f
    LDX     t0, s1, C_RTT_LATEST
    LDX     t1, s1, C_RTT_SMOOTH
    bltu    t1, t0, 11f
    mv      t0, t1
11: srli    s4, t0, 3
    add     s4, s4, t0
    bgeu    s4, t0, 10f
    li      s4, NONE
    j       15f
10: li      t0, K_GRANULARITY
    bltu    t0, s4, 12f
    mv      s4, t0
12: ld      t0, ST_NOW(s9)
    sub     s5, t0, s4
    bgeu    t0, s4, 13f
15: li      s5, NONE
13: li      s8, 0
    li      s6, 0
    sd      zero, DL_EARLIEST(sp)
    sd      zero, DL_LAST(sp)
    sd      zero, DL_SPAN(sp)
    LDX     t0, s1, C_SENT_COUNT
    beqz    t0, 5f
    LDX     t0, s1, C_SENT_CAP
    LDX     t1, s1, C_SENT
    slli    t0, t0, 7
    add     t0, t0, t1
    add     t0, t0, s9
    ld      t1, QPH_COUNT(t0)
    ld      t0, QPH_OFFSET(t0)
    add     t0, t0, s9
    sd      t0, DL_HIST(sp)
    sd      t1, DL_REMAIN(sp)
1:  LDX     t0, s1, C_SENT_COUNT
    bgeu    s6, t0, 5f
    mv      a0, s6
    RECORD_PTR
    addi    s6, s6, 1
    ld      t0, SR_INFO(a0)
    li      t1, (SRF_LIVE << 24)
    and     t1, t0, t1
    beqz    t1, 1b
    srli    t1, t0, 16
    andi    t1, t1, 0xFF
    bne     t1, s2, 1b
    ld      t1, SR_PN(a0)
    bltu    s7, t1, 1b
    ld      t2, SR_TIME(a0)
    sub     t3, s7, t1
    li      t4, K_PACKET_THRESHOLD
    bgeu    t3, t4, 2f
    li      t4, NONE
    beq     s5, t4, 14f
    bgeu    s5, t2, 2f
14: add     t3, t2, s4
    bltu    t3, t2, 1b
    ld      t4, SP_LOSS_TIME(s3)
    bgeu    t3, t4, 1b
    sd      t3, SP_LOSS_TIME(s3)
    j       1b
2:  srli    t3, t0, 24                      # lost
    andi    t4, t3, SRF_FLIGHT
    beqz    t4, 21f
    bgeu    s8, t2, 21f
    mv      s8, t2
21: andi    t4, t3, SRF_ELICIT
    beqz    t4, 3f
    LDX     t0, s1, C_RTT_FIRST
    bgeu    t0, t2, 3f
    ld      t0, DL_HIST(sp)
    ld      t1, DL_REMAIN(sp)
    li      t3, 0                          # no crossed ACK barrier
22: beqz    t1, 24f
    ld      t4, QPH_TIME(t0)
    bgeu    t4, t2, 24f
    ld      t5, QPH_INFO(t0)
    andi    t5, t5, QPH_ACKED
    beqz    t5, 23f
    mv      t3, t4
23: addi    t0, t0, QPH_ENTRY_SIZE
    addi    t1, t1, -1
    j       22b
24: sd      t0, DL_HIST(sp)
    sd      t1, DL_REMAIN(sp)
    ld      t0, DL_EARLIEST(sp)
    beqz    t0, 25f
    beqz    t3, 26f
    ld      t0, DL_LAST(sp)
    beq     t3, t0, 26f
25: mv      t0, t2
26: sd      t0, DL_EARLIEST(sp)
    sd      t2, DL_LAST(sp)
    sub     t2, t2, t0
    ld      t1, DL_SPAN(sp)
    bgeu    t1, t2, 3f
    sd      t2, DL_SPAN(sp)
3:  sub     t0, s1, s9
    sub     a0, a0, s9
    sd      t0, (FL + QRG_CONN)(sp)
    sd      a0, (FL + QRG_RECORD)(sp)
    sd      zero, (FL + QRG_ACKED)(sp)
    mv      a0, s9
    addi    a1, sp, (FL)
    call    quic_record_gone
    j       1b
5:  beqz    s8, 6f
    sd      s8, FL(sp)
    mv      a0, s1
    addi    a1, sp, FL
    addi    a2, s9, ST_NOW
    call    quic_cc_lost
6:  ld      t0, DL_SPAN(sp)
    beqz    t0, 9f
    mv      a0, s1
    addi    a1, sp, DL_SPAN
    call    quic_persistent_congestion
9:  li      a0, QUIC_OK
    j       7f
8:  li      a0, QUIC_INVALID_ARGUMENT
7:  LEAVE   16 + SPACE_PTR_LOCALS + DL_PC_LOCALS
END_FUNCTION quic_detect_loss

/* ---------------------------------------------------------------- Congestion control (NewReno) */

/* quic_cc_acked(cc, sent_time, size, window_underused) -> status. See docs/reference/recovery.md. */
LOCAL_FUNCTION quic_cc_acked
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a3, 0(a3)
    beqz    a3, 7f
    li      a0, QUIC_OK
    ret
7:  ld      a1, 0(a1)
    ld      a3, CC_RECOVERY(a0)
    bgeu    a3, a1, 9f
    ld      a2, 0(a2)
    ld      a3, CC_CWND(a0)
    ld      a4, CC_SSTHRESH(a0)
    bltu    a3, a4, 2f
    beqz    a3, 8f
    li      a4, MAX_DATAGRAM
    mulhu   a5, a2, a4
    bnez    a5, 8f
    mul     a2, a2, a4
    li      a4, 64
    li      a5, 0
    # Extract the quotient from the most significant bit down.
1:  addi    a4, a4, -1
    slli    a5, a5, 1
    srl     a6, a2, a4
    bltu    a6, a3, 3f
    sll     a6, a3, a4
    sub     a2, a2, a6
    addi    a5, a5, 1
3:  bnez    a4, 1b
    mv      a2, a5
2:  add     a2, a3, a2
    bltu    a2, a3, 8f
    sd      a2, CC_CWND(a0)
9:  li      a0, QUIC_OK
    ret
8:  li      a0, QUIC_INVALID_ARGUMENT
    ret
    .option pop
END_FUNCTION quic_cc_acked

/* quic_cc_lost(conn, sent_time, now) -> status. See docs/reference/recovery.md. */
LOCAL_FUNCTION quic_cc_lost
    UNWIND_END_PROLOGUE
    addi    a5, a0, 2047
    ld      a1, 0(a1)
    ld      a3, (C_RECOVERY - 2047)(a5)
    bgeu    a3, a1, 9f
    ld      a2, 0(a2)
    sd      a2, (C_RECOVERY - 2047)(a5)
    ld      a3, (C_CWND - 2047)(a5)
    srli    a3, a3, 1
    sd      a3, (C_SSTHRESH - 2047)(a5)
    li      a4, MINIMUM_WINDOW
    bgeu    a3, a4, 1f
    mv      a3, a4
1:  sd      a3, (C_CWND - 2047)(a5)
9:  li      a0, QUIC_OK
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
 * s2 index, s3 the earliest time, s4 the space record.
 */
LOCAL_FUNCTION quic_set_loss_timer
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s2, 8(sp)
    UNWIND_SAVE s2, 8
    sd      s3, 16(sp)
    UNWIND_SAVE s3, 16
    sd      s4, 24(sp)
    UNWIND_SAVE s4, 24
    sd      s1, 32(sp)
    UNWIND_SAVE s1, 32
    UNWIND_END_PROLOGUE
    mv      s1, a0
    sd      a1, 40(sp)
    li      s3, NONE
    li      s2, 0
1:  mv      a1, s2
    sd      a1, 48(sp)
    addi    a0, sp, 48
    addi    a1, sp, 56
    call    quic_space
    ld      a0, 56(sp)
    add     a0, s1, a0
    ld      t0, SP_LOSS_TIME(a0)
    bgeu    t0, s3, 11f
    mv      s3, t0
11: addi    s2, s2, 1
    li      t0, 3
    bltu    s2, t0, 1b
    li      t0, -1
    bne     s3, t0, 8f
    ld      t0, C_STATE(s1)
    li      t1, CS_CLOSING
    bgeu    t0, t1, 8f
    ld      t0, C_ROLE(s1)
    beqz    t0, 12f
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_VALIDATED
    bnez    t0, 12f
    # Compare double-width 3*rx with tx + the sender's datagram size.
    LDX     t0, s1, C_RX_BYTES
    li      t1, 3
    mul     t2, t0, t1
    mulhu   t3, t0, t1
    LDX     t0, s1, C_TX_BYTES
    addi    t1, t0, MAX_DATAGRAM
    sltu    t4, t1, t0
    bltu    t3, t4, 8f
    bne     t3, t4, 12f
    bltu    t2, t1, 8f
12: li      s2, 0
2:  mv      a1, s2
    sd      a1, 48(sp)
    addi    a0, sp, 48
    addi    a1, sp, 56
    call    quic_space
    ld      a0, 56(sp)
    add     a0, s1, a0
    mv      s4, a0
    ld      t0, SP_ELICIT(s4)
    beqz    t0, 3f
    li      t1, SPACE_APP
    bne     s2, t1, 21f
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_CONFIRMED
    beqz    t0, 3f
21: mv      a0, s1
    mv      a1, s2
    sd      a1, 48(sp)
    addi    a1, sp, 48
    addi    a2, sp, 56
    call    quic_pto_period
    bnez    a0, 91f
    ld      a0, 56(sp)
    j       92f
91: li      a0, NONE
92:
    ld      t0, SP_LAST_ELICIT(s4)
    PTO_DEADLINE t0
    bgeu    t0, s3, 3f
    mv      s3, t0
3:  addi    s2, s2, 1
    li      t0, 3
    bltu    s2, t0, 2b
    li      t0, -1
    bne     s3, t0, 8f
    ld      t0, SP_ELICIT(s4)               # unconfirmed Application flight cannot trigger a probe
    bnez    t0, 8f
    ld      t0, C_ROLE(s1)                  # the anti-deadlock probe of a client
    bnez    t0, 8f
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_CONFIRMED
    bnez    t0, 8f
    ld      t0, (C_SPACES + SP_SIZE * SPACE_HANDSHAKE + SP_LARGEST_ACKED)(s1)
    li      t1, NONE
    bne     t0, t1, 8f
    mv      a0, s1
    li      a1, SPACE_INITIAL
    sd      a1, 48(sp)
    addi    a1, sp, 48
    addi    a2, sp, 56
    call    quic_pto_period
    bnez    a0, 91f
    ld      a0, 56(sp)
    j       92f
91: li      a0, NONE
92:
    ld      t0, 40(sp)
    ld      t0, 0(t0)
    PTO_DEADLINE t0
    mv      s3, t0
8:  SDX     s3, s1, C_LOSS_AT
    li      a0, QUIC_OK
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    ld      s2, 8(sp)
    UNWIND_RESTORE s2
    ld      s3, 16(sp)
    UNWIND_RESTORE s3
    ld      s4, 24(sp)
    UNWIND_RESTORE s4
    ld      s1, 32(sp)
    UNWIND_RESTORE s1
    addi    sp, sp, 64
    UNWIND_FREE 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_set_loss_timer

/*
 * quic_on_loss_timer(state, connection) -> status. The connection word is
 * the state-relative offset of the live connection. Detect loss in the
 * space of the earliest loss time, or a probe timeout: the space of the
 * earliest probe sends an ack-eliciting probe, with its unacknowledged CRYPTO
 * data again, and the backoff doubles (RFC 9002 section 6.2.4).
 * s2 index, s3 the earliest, s4 its space, s5 the space record.
 */
LOCAL_FUNCTION quic_on_loss_timer
    ENTER   16 + SPACE_PTR_LOCALS, 0, 1
    mv      s6, a0
    ld      s1, 0(a1)
    add     s1, s1, s6
    li      s3, NONE
    li      s4, 0
    li      s2, 0
1:  mv      a1, s2
    SPACE_PTR 16
    ld      t0, SP_LOSS_TIME(a0)
    bgeu    t0, s3, 2f
    mv      s3, t0
    mv      s4, s2
2:  addi    s2, s2, 1
    li      t0, 3
    bltu    s2, t0, 1b
    li      t0, -1
    beq     s3, t0, 3f
    sub     t0, s1, s6
    sd      t0, FL(sp)
    sd      s4, (FL + 8)(sp)
    mv      a0, s6
    addi    a1, sp, FL
    call    quic_detect_loss
    RING_TIDY s6
    mv      a0, s1
    addi    a1, s6, ST_NOW
    call    quic_set_loss_timer
    j       9f
3:  li      s4, NONE                        # PTO: the space whose probe is earliest
    li      s2, 0
4:  mv      a1, s2
    SPACE_PTR 16
    mv      s5, a0
    ld      t0, SP_ELICIT(s5)
    beqz    t0, 5f
    li      t1, SPACE_APP
    bne     s2, t1, 41f
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_CONFIRMED
    beqz    t0, 5f
41: mv      a0, s1
    mv      a1, s2
    PTO_PERIOD a1
    ld      t0, SP_LAST_ELICIT(s5)
    PTO_DEADLINE t0
    bgeu    t0, s3, 5f
    mv      s3, t0
    mv      s4, s2
5:  addi    s2, s2, 1
    li      t0, 3
    bltu    s2, t0, 4b
    li      t0, -1
    bne     s4, t0, 6f
    li      s4, SPACE_INITIAL               # the anti-deadlock probe: Handshake when its keys exist
    li      a1, SPACE_HANDSHAKE
    SPACE_PTR 16
    ld      t0, SP_FLAGS(a0)
    andi    t1, t0, SPF_TX
    beqz    t1, 6f
    andi    t1, t0, SPF_DISCARDED
    bnez    t1, 6f
    li      s4, SPACE_HANDSHAKE
6:  mv      a1, s4
    SPACE_PTR 16
    mv      s5, a0
    ld      t0, SP_FLAGS(s5)
    ori     t0, t0, SPF_PROBE
    sd      t0, SP_FLAGS(s5)
    li      t1, SPACE_APP
    beq     s4, t1, 7f
    sub     t0, s1, s6
    sd      t0, (FL + QCU_CONN)(sp)
    sd      s4, (FL + QCU_SPACE)(sp)
    mv      a0, s6
    addi    a1, sp, FL
    addi    a2, sp, (FL + QCU_SIZE)
    call    quic_crypto_unacked
    ld      t0, (FL + QCU_SIZE)(sp)
    sd      t0, SP_CTX_SENT(s5)
7:  LDX     t0, s1, C_PTO_COUNT
    addi    t0, t0, 1
    beqz    t0, 8f
    SDX     t0, s1, C_PTO_COUNT
8:  mv      a0, s1
    addi    a1, s6, ST_NOW
    call    quic_set_loss_timer
9:  LEAVE   16 + SPACE_PTR_LOCALS, 0, 1
END_FUNCTION quic_on_loss_timer

/*
 * quic_crypto_unacked(state, request, result) -> status.
 * Read the occupied sent-ring span in logical order. The result starts at
 * SP_CTX_SENT and is lowered only by a CRYPTO ref in a live matching record.
 */
LOCAL_FUNCTION quic_crypto_unacked
    UNWIND_END_PROLOGUE
    ld      a3, QCU_CONN(a1)
    ld      a4, QCU_SPACE(a1)
    add     a3, a0, a3
    li      a5, SP_SIZE
    mul     a5, a4, a5
    add     a5, a3, a5
    ld      a5, (C_SPACES + SP_CTX_SENT)(a5)
    li      t0, C_SENT
    add     a3, a3, t0
    ld      a6, (C_SENT_COUNT - C_SENT)(a3)
    beqz    a6, 8f
    ld      a7, 0(a3)
    add     a7, a0, a7
    ld      t0, (C_SENT_CAP - C_SENT)(a3)
    slli    t0, t0, 7
    add     t0, a7, t0
    ld      t1, (C_SENT_HEAD - C_SENT)(a3)
    slli    t1, t1, 7
    add     t1, a7, t1
1:  lbu     t2, (SR_INFO + 3)(t1)
    andi    t2, t2, SRF_LIVE
    beqz    t2, 5f
    lbu     t2, (SR_INFO + 2)(t1)
    bne     t2, a4, 5f
    lbu     t2, (SR_INFO + 4)(t1)
    addi    a3, t1, SR_FRAMES
2:  beqz    t2, 5f
    lbu     a1, 0(a3)
    li      a0, FR_CRYPTO
    bne     a1, a0, 3f
    ld      a1, 8(a3)
    slli    a1, a1, 16
    srli    a1, a1, 16
    sltu    a0, a1, a5
    neg     a0, a0
    xor     a1, a1, a5
    and     a1, a1, a0
    xor     a5, a5, a1
3:  addi    a3, a3, 16
    addi    t2, t2, -1
    j       2b
5:  addi    t1, t1, SR_SIZE
    bne     t1, t0, 6f
    mv      t1, a7
6:  addi    a6, a6, -1
    bnez    a6, 1b
8:  sd      a5, 0(a2)
    li      a0, 0
    ret
END_FUNCTION quic_crypto_unacked

/* quic_persistent_congestion(conn, span) -> status. See docs/reference/recovery.md. */
LOCAL_FUNCTION quic_persistent_congestion
    li      t1, C_RTT_VAR
    add     t1, a0, t1
    ld      t0, 0(t1)
    srli    t1, t0, 62
    bnez    t1, 9f
    slli    t0, t0, 2
    li      t1, K_GRANULARITY
    bgeu    t0, t1, 1f
    mv      t0, t1
1:  li      t1, C_RTT_SMOOTH
    add     t1, a0, t1
    ld      t1, 0(t1)
    add     t2, t0, t1
    bltu    t2, t0, 9f
    li      t1, C_P_ACK_DELAY
    add     t1, a0, t1
    ld      t1, 0(t1)
    add     t0, t2, t1
    bltu    t0, t2, 9f
    /* Any overflow makes the duration too large for the unsigned span. */
    add     t2, t0, t0
    bltu    t2, t0, 9f
    add     t1, t2, t0
    bltu    t1, t2, 9f
    ld      t0, 0(a1)
    bgeu    t1, t0, 9f
    li      t1, C_CWND
    add     t1, a0, t1
    ld      t0, C_RTT_LATEST - C_CWND(t1)
    li      t2, MINIMUM_WINDOW
    sd      t2, 0(t1)
    sd      zero, C_RECOVERY - C_CWND(t1)
    sd      t0, C_RTT_MIN - C_CWND(t1)
9:  li      a0, 0
    ret
END_FUNCTION quic_persistent_congestion

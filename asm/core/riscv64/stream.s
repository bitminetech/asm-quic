/*
 * Bidirectional streams (RFC 9000 sections 2, 3 and 4): slots, the send queue
 * with its acknowledged and lost ranges, the receive segments, flow control,
 * and what the application hears. s1 the connection, where a function uses it.
 */

.set ERR_FLOW_CONTROL, 0x03
.set ERR_STREAM_LIMIT, 0x04
.set ERR_STREAM_STATE, 0x05
.set ERR_FINAL_SIZE, 0x06

/* ---------------------------------------------------------------- Slots */

/*
 * quic_stream_new(state, request) -> status. Link the first free stream
 * to the connection in QSN_CONN. A pending local ID is NONE.
 */
LOCAL_FUNCTION quic_stream_new
    ENTER   CONN_PTR_LOCALS
    mv      s9, a0
    mv      s0, a1
    ld      t0, ST_STREAM_OFF(s9)
    add     s4, s9, t0
    mv      a0, s4
    addi    a1, s9, ST_STREAM_COUNT
    li      t0, S_SIZE
    sd      t0, FL(sp)
    addi    a2, sp, FL
    addi    a3, sp, FL + 8
    call    quic_alloc_slot
    bnez    a0, 9f
    ld      s1, QSN_CONN(s0)
    add     s1, s1, s9
    ld      t0, FL + 8(sp)
    add     s4, s4, t0
    sub     t0, s1, s9
    sd      t0, FL(sp)
    addi    a0, s9, ST_CONN_OFF
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_conn_index
    ld      a0, (FL + 8)(sp)
    sd      a0, S_CONN(s4)
    lwu     t0, C_GEN(s1)
    sd      t0, S_CONN_GEN(s4)
    ld      a1, QSN_ID(s0)
    ld      t1, QSN_TAG(s0)
    sd      a1, S_ID(s4)
    sd      t1, S_TAG(s4)
    li      t0, SF_TELL_OPEN
    addi    a1, a1, 1
    bnez    a1, 1f
    ori     t0, t0, SF_LOCAL
1:  sd      t0, S_FLAGS(s4)
    li      t0, NONE
    sd      t0, S_RX_FINAL(s4)
    CFG     t0, QUIC_CFG_STREAM_DATA
    sd      t0, S_RX_MAX(s4)
    addi    t6, s1, 2047
    ld      t0, (C_P_SD_LOCAL - 2047)(t6)
    bnez    a1, 2f
    ld      t0, (C_P_SD_REMOTE - 2047)(t6)
2:  sd      t0, S_TX_MAX(s4)
    ld      t0, (C_STREAM_HEAD - 2047)(t6)
    sd      t0, S_NEXT(s4)
    sub     t0, s4, s9
    sd      t0, FL(sp)
    addi    a0, s9, ST_STREAM_OFF
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_stream_index
    ld      a0, (FL + 8)(sp)
    SDX     a0, s1, C_STREAM_HEAD
    li      a0, 0
9:  LEAVE   CONN_PTR_LOCALS
END_FUNCTION quic_stream_new

/*
 * quic_stream_free(state, offset): its chunks and segments go, it leaves the list of
 * its connection, and the slot is free.
 */
LOCAL_FUNCTION quic_stream_free
    ENTER   STREAM_PTR_LOCALS + HEAP_FREE_LOCALS
    mv      s9, a0
    ld      a1, 0(a1)
    add     a1, a1, s9
    mv      s2, a1
    addi    a1, a1, S_CONN                 # borrow the slot's index word
    addi    a0, s9, ST_CONN_OFF
    addi    a2, sp, (FL + 8)
    call    quic_conn_at
    ld      a0, (FL + 8)(sp)
    add     a0, a0, s9
    mv      s3, a0
1:  ld      a0, S_Q_HEAD(s2)
    beqz    a0, 2f
    add     t0, s9, a0
    ld      t0, Q_NEXT(t0)
    sd      t0, S_Q_HEAD(s2)
    HEAP_FREE STREAM_PTR_LOCALS
    j       1b
2:  ld      a0, S_RX_HEAD(s2)
    beqz    a0, 3f
    add     t0, s9, a0
    ld      t0, R_NEXT(t0)
    sd      t0, S_RX_HEAD(s2)
    HEAP_FREE STREAM_PTR_LOCALS
    j       2b
3:  /* Unlink using the stream table index. */
    sub     t0, s2, s9
    sd      t0, FL(sp)
    addi    a0, s9, ST_STREAM_OFF
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_stream_index
    ld      s4, (FL + 8)(sp)
    LDX     t0, s3, C_STREAM_HEAD
    bne     t0, s4, 4f
    ld      t1, S_NEXT(s2)
    SDX     t1, s3, C_STREAM_HEAD
    j       6f
4:  li      t1, -1
    beq     t0, t1, 6f
    mv      a0, t0
    STREAM_PTR
    ld      t0, S_NEXT(a0)
    bne     t0, s4, 4b
    ld      t1, S_NEXT(s2)
    sd      t1, S_NEXT(a0)
6:  sw      zero, S_USED(s2)
    li      a0, QUIC_OK
    LEAVE   STREAM_PTR_LOCALS + HEAP_FREE_LOCALS
END_FUNCTION quic_stream_free

/* quic_stream_find(state, head, id, offset): see docs/reference/streams.md. */
LOCAL_FUNCTION quic_stream_find
    UNWIND_END_PROLOGUE
    ld      t0, ST_STREAM_OFF(a0)
    ld      t1, 0(a1)
    ld      a2, 0(a2)
    li      t2, S_SIZE
    li      t3, NONE
1:  beq     t1, t3, 2f
    mul     t1, t1, t2
    add     t1, t1, t0
    add     t4, a0, t1
    ld      t5, S_ID(t4)
    beq     t5, a2, 2f
    ld      t1, S_NEXT(t4)
    j       1b
2:  sd      t1, 0(a3)
    li      a0, 0
    ret
END_FUNCTION quic_stream_find

/* quic_assign_ids(state, connection_offset): see docs/reference/streams.md. */
LOCAL_FUNCTION quic_assign_ids
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    add     a1, a0, a1
    ld      a2, ST_STREAM_OFF(a0)
    add     a2, a0, a2
    ld      a5, C_ROLE(a1)
    li      t0, 2048
    add     a1, a1, t0
    ld      a3, (C_LOCAL_OPEN - 2048)(a1)
    ld      a4, (C_P_STREAMS - 2048)(a1)
    li      a7, S_SIZE
    li      t2, NONE
1:  bgeu    a3, a4, 4f
    ld      a6, (C_STREAM_HEAD - 2048)(a1)
    li      a0, 0
2:  beq     a6, t2, 3f
    mul     t0, a6, a7
    add     t0, a2, t0
    ld      t1, S_ID(t0)
    bne     t1, t2, 5f
    mv      a0, t0
5:  ld      a6, S_NEXT(t0)
    j       2b
3:  beqz    a0, 4f
    slli    t0, a3, 2
    or      t0, t0, a5
    sd      t0, S_ID(a0)
    addi    a3, a3, 1
    sd      a3, (C_LOCAL_OPEN - 2048)(a1)
    j       1b
4:  li      a0, 0
    ret
END_FUNCTION quic_assign_ids

/* ---------------------------------------------------------------- Events of the application */

/*
 * quic_on_open_stream(event, state, actions) -> status: a new stream of ours on the connection; its ID
 * comes when MAX_STREAMS allows. STREAM_OPENED tells the application its
 * handle; a handle 0 means no slot was free or the connection is gone.
 */
LOCAL_FUNCTION quic_on_open_stream
    ENTER   16 + 32, 0, 1
    mv      s5, a0
    mv      s2, a1
    mv      s3, a2
    addi    a1, a0, QUIC_EV_CONN
    mv      a0, s2
    addi    a2, sp, 80
    call    quic_conn
    ld      a0, 80(sp)
    beqz    a0, 7f
    add     s1, s2, a0
    ld      t0, C_STATE(s1)
    li      t1, CS_ACTIVE
    bne     t0, t1, 7f
    li      t0, NONE
    sd      t0, 88(sp)
    ld      t0, QUIC_EV_OPEN_TAG(s5)
    sd      t0, 96(sp)
    mv      a0, s2
    addi    a1, sp, 80
    call    quic_stream_new
    bnez    a0, 7f
    mv      a0, s2
    ld      a1, 80(sp)
    sd      a1, FL(sp)
    addi    a1, sp, FL
    call    quic_assign_ids
    j       9f
7:  li      a0, QUIC_ACTION_STREAM_OPENED   # no stream: handle 0
    li      a1, QUIC_ACT_OPENED_SIZE
    sd      a0, (FL + 16)(sp)
    sd      a1, (FL + 24)(sp)
    mv      a0, s3
    addi    a1, sp, (FL + 16)
    addi    a2, sp, (FL + 32)
    call    quic_action
    bnez    a0, 9f
    ld      t1, (FL + 32)(sp)
    add     t1, t1, s3
    ld      t0, QUIC_EV_CONN(s5)
    sd      t0, QUIC_ACT_S_CONN(t1)
    ld      t0, QUIC_EV_OPEN_TAG(s5)
    sd      t0, QUIC_ACT_S_TAG(t1)
9:  LEAVE   16 + 32, 0, 1
END_FUNCTION quic_on_open_stream

/* Retain the next linked entry after shortening the save sequence. */
.space 4

/*
 * quic_on_stream_write(event, state) -> status. The event and state are
 * disjoint. A successful call ignores an ineligible stream, queues the
 * data or resets the stream with code zero on exhaustion. Check the QUIC
 * offset limit before adding the byte count. Both copy spans are aligned.
 */
LOCAL_FUNCTION quic_on_stream_write
    ENTER   0, 0, 1
    mv      s1, a1
    mv      s5, a0
    addi    a1, a0, QUIC_EV_STREAM
    mv      a0, s1
    addi    a2, sp, 80
    call    quic_stream
    ld      a0, 80(sp)
    beqz    a0, 9f
    add     s2, s1, a0
    ld      t0, S_FLAGS(s2)
    ANDV    t0, (SF_FIN_WANT | SF_RESET)
    bnez    t0, 9f
    ld      s6, QUIC_EV_WRITE_COUNT(s5)
    beqz    s6, 9f
    ld      t0, S_WRITTEN(s2)
    li      t1, 0x3fffffffffffffff
    sub     t1, t1, t0
    bltu    t1, s6, 8f
    ld      t1, S_Q_BASE(s2)
    sub     t0, t0, t1
    add     t0, t0, s6
    ld      t1, (ST_CONFIG + QUIC_CFG_STREAM_QUEUE)(s1)
    bltu    t1, t0, 8f
    addi    a0, s6, Q_DATA
    sd      a0, 96(sp)
    mv      a0, s1
    addi    a1, sp, 96
    addi    a2, sp, 104
    call    quic_heap_alloc
    ld      a0, 104(sp)
    beqz    a0, 8f
    mv      s3, a0
    add     s4, s1, s3
    sd      zero, Q_NEXT(s4)
    sd      s6, Q_LEN(s4)
    addi    a0, s4, Q_DATA
    addi    a1, s5, QUIC_EV_WRITE_DATA
    sd      s6, 96(sp)
    addi    a2, sp, 96
    call    quic_copy
    ld      t0, S_Q_TAIL(s2)
    beqz    t0, 1f
    add     t0, s1, t0
    sd      s3, Q_NEXT(t0)
    j       2f
1:  sd      s3, S_Q_HEAD(s2)
    ld      t0, S_WRITTEN(s2)
    sd      t0, S_Q_BASE(s2)
2:  sd      s3, S_Q_TAIL(s2)
    ld      t0, S_WRITTEN(s2)
    add     t0, t0, s6
    sd      t0, S_WRITTEN(s2)
    j       9f
8:  mv      a0, s1
    addi    a1, sp, 80
    addi    a2, sp, 88
    sd      zero, 0(a2)
    call    quic_stream_reset_local
9:  li      a0, 0
    LEAVE   0, 0, 1
END_FUNCTION quic_on_stream_write
/* Preserve the next linked entry after removing the unaligned copy path. */
.space 46

/* quic_on_stream_close(event, state) -> status. Keep the zero lookup
 * status and set FIN_WANT only for a live handle. */
LOCAL_FUNCTION quic_on_stream_close
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    mv      a2, a0
    mv      a0, a1
    sd      a0, 8(sp)
    addi    a1, a2, QUIC_EV_STREAM
    mv      a2, sp
    call    quic_stream
    ld      a1, 0(sp)
    beqz    a1, 9f
    ld      a2, 8(sp)
    add     a2, a2, a1
    ld      a1, S_FLAGS(a2)
    ori     a1, a1, SF_FIN_WANT
    sd      a1, S_FLAGS(a2)
9:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_on_stream_close
/* Preserve the entry alignment of the following stream handlers. */
.space 32

/* quic_on_stream_reset(event, state) -> status: the application resets the stream both ways with its code. */
LOCAL_FUNCTION quic_on_stream_reset
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    mv      a2, a0
    mv      a0, a1
    sd      a0, 8(sp)
    addi    a1, a2, QUIC_EV_STREAM
    mv      a2, sp
    call    quic_stream
    ld      a1, 0(sp)
    beqz    a1, 9f
    ld      a0, 8(sp)
    mv      a1, sp
    ld      a2, 16(sp)
    addi    a2, a2, QUIC_EV_CODE
    call    quic_stream_reset_local
9:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_on_stream_reset
/* Keep the next linked entry stable after reducing the frame. */
.space 32

/*
 * quic_stream_reset_local(state, stream_offset, code) -> status: RESET_STREAM and STOP_SENDING with
 * the code go out; the queue is dropped; the peer's data is no longer heard.
 * The application is not told.
 */
LOCAL_FUNCTION quic_stream_reset_local
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    ld      a3, 0(a1)
    add     a3, a0, a3
    ld      a4, 0(a2)
    sd      a4, S_APP_CODE(a3)
    ld      t0, S_FLAGS(a3)
    mv      t1, t0
    ANDV    t1, SF_RESET
    bnez    t1, 9f
    ORV     t0, (SF_RESET | SF_RESET_SEND | SF_TOLD_RESET)
    andi    t1, t0, SF_RX_DONE
    bnez    t1, 1f
    ORV     t0, (SF_STOP_SEND | SF_RX_DONE)
1:  BICV    t0, (SF_TELL_RESET | SF_TELL_FIN)
    sd      t0, S_FLAGS(a3)
    call    quic_stream_drop
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_reset_local
/* Keep the next linked entry stable after reducing the frame. */
.space 48

/* quic_stream_drop(state, stream_offset) -> status. */
LOCAL_FUNCTION quic_stream_drop
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    add     t0, a0, t0
    sd      a0, 0(sp)
    sd      t0, 8(sp)
1:  ld      t0, 8(sp)
    ld      t1, S_Q_HEAD(t0)
    beqz    t1, 2f
    ld      a0, 0(sp)
    add     t2, a0, t1
    ld      t2, Q_NEXT(t2)
    sd      t2, S_Q_HEAD(t0)
    sd      t1, 16(sp)
    addi    a1, sp, 16
    call    quic_heap_free
    j       1b
2:  sd      zero, S_Q_TAIL(t0)
    sd      zero, S_NLOST(t0)
    ld      t1, S_FLAGS(t0)
    andi    t1, t1, SF_RX_DONE
    beqz    t1, 3f
    ld      a0, 0(sp)
    sub     t1, t0, a0
    sd      t1, 16(sp)
    addi    a1, sp, 16
    call    quic_stream_drop_rx
3:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_drop
/* Keep the next linked entry stable after reducing the frame. */
.space 32

/* quic_stream_drop_rx(state, stream_offset) -> status. */
LOCAL_FUNCTION quic_stream_drop_rx
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    add     t0, a0, t0
    sd      a0, 0(sp)
    sd      t0, 8(sp)
1:  ld      t0, 8(sp)
    ld      t1, S_RX_HEAD(t0)
    beqz    t1, 2f
    ld      a0, 0(sp)
    add     t2, a0, t1
    ld      t2, R_NEXT(t2)
    sd      t2, S_RX_HEAD(t0)
    sd      t1, 16(sp)
    addi    a1, sp, 16
    call    quic_heap_free
    j       1b
2:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_drop_rx

/* ---------------------------------------------------------------- Acknowledged and lost data */

/*
 * quic_stream_acked(state, request) -> status. Add the exact ACK interval,
 * advance the contiguous prefix, and reschedule any omitted data range.
 */
LOCAL_FUNCTION quic_stream_acked
    ENTER   0, 0, 2
    mv      s1, a0
    ld      a2, QSA_STREAM(a1)
    sd      a2, 104(sp)
    add     s0, s1, a2
    ld      s3, QSA_START(a1)
    ld      s4, QSA_LENGTH(a1)
    add     s4, s4, s3
    ld      a3, QSA_FIN(a1)
    ld      a2, S_FLAGS(s0)
    mv      a4, a2
    ANDV    a4, SF_RESET
    bnez    a4, 9f
    beqz    a3, 1f
    ori     a2, a2, SF_FIN_SENT
    sd      a2, S_FLAGS(s0)
    li      a2, 1                           # the FIN is acknowledged: kept in S_NACKS bit 63
    slli    a2, a2, 63
    ld      a4, S_NACKS(s0)
    or      a4, a4, a2
    sd      a4, S_NACKS(s0)
1:  addi    a0, s0, S_NACKS
    sd      s3, 80(sp)
    sd      s4, (80 + 8)(sp)
    li      a2, S_ACKS_CAP
    sd      a2, (80 + 16)(sp)
    addi    a1, sp, 80
    call    quic_ranges_add
    li      a2, QUIC_BUFFER_TOO_SMALL
    bne     a0, a2, 5f
    ld      a2, S_ACKED(s0)
    bltu    a2, s3, 2f
    bgeu    a2, s4, 5f                     # a contiguous ACK consumes no slot
    sd      s4, S_ACKED(s0)
    j       5f
2:  ld      a2, (S_ACKS + 16 * (S_ACKS_CAP - 1))(s0)
    bgeu    s3, a2, 3f                     # omit the incoming latest range
    mv      s3, a2                         # retain the incoming range, omit the old latest
    ld      s4, (S_ACKS + 16 * (S_ACKS_CAP - 1) + 8)(s0)
    li      a2, (S_ACKS_CAP - 1)
    sb      a2, S_NACKS(s0)
    addi    a0, s0, S_NACKS
    addi    a1, sp, 80
    call    quic_ranges_add
3:  mv      a0, s1
    addi    a1, sp, (80 + 24)
    call    quic_stream_advance
    mv      a0, s0
    sd      s3, (80 + QSL_START)(sp)
    sd      s4, (80 + QSL_END)(sp)
    sd      zero, (80 + QSL_FIN)(sp)       # FIN is acknowledged independently
    addi    a1, sp, 80
    call    quic_stream_lost
    j       9f
5:  mv      a0, s1
    addi    a1, sp, (80 + 24)
    call    quic_stream_advance
9:  li      a0, QUIC_OK
    LEAVE   0, 0, 2
END_FUNCTION quic_stream_acked

/*
 * quic_stream_advance(state, streamOffset) -> status. Consume the contiguous
 * ACK prefix, release fully acknowledged chunks and mark completed FINs.
 */
LOCAL_FUNCTION quic_stream_advance
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 40(sp)
    UNWIND_SAVE ra, 40
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    add     t0, a0, t0
    sd      a0, 0(sp)
    sd      t0, 8(sp)
1:  ld      t0, 8(sp)
    lbu     t1, S_NACKS(t0)
    beqz    t1, 3f
    ld      t2, S_ACKS(t0)
    ld      a2, (S_ACKS + 8)(t0)
    ld      a3, S_ACKED(t0)
    bltu    a3, t2, 3f
    bgeu    a3, a2, 11f
    mv      a3, a2
11: sd      a3, S_ACKED(t0)
    addi    a0, t0, S_NACKS
    li      a1, S_ACKS_CAP
    sd      zero, 16(sp)
    sd      a1, 24(sp)
    addi    a1, sp, 16
    call    quic_ranges_remove
    j       1b
3:  ld      t0, 8(sp)
    ld      t1, S_Q_HEAD(t0)
    beqz    t1, 5f
    ld      a0, 0(sp)
    add     t2, a0, t1
    ld      a2, Q_LEN(t2)
    ld      a3, S_Q_BASE(t0)
    add     a2, a3, a2
    ld      a3, S_ACKED(t0)
    bltu    a3, a2, 5f
    sd      a2, S_Q_BASE(t0)
    ld      t2, Q_NEXT(t2)
    sd      t2, S_Q_HEAD(t0)
    bnez    t2, 4f
    sd      zero, S_Q_TAIL(t0)
4:  sd      t1, 16(sp)
    addi    a1, sp, 16
    call    quic_heap_free
    j       3b
5:  ld      t1, S_NACKS(t0)
    bgez    t1, 9f
    ld      t1, S_ACKED(t0)
    ld      t2, S_WRITTEN(t0)
    bltu    t1, t2, 9f
    ld      t1, S_FLAGS(t0)
    ori     t1, t1, SF_FIN_ACKED
    sd      t1, S_FLAGS(t0)
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 40(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_advance
.space 48

/*
 * quic_stream_lost(stream, request) -> status. A STREAM frame was lost.
 * the part not yet acknowledged joins the lost ranges, and a FIN goes out again.
 */
LOCAL_FUNCTION quic_stream_lost
    ENTER   32
    mv      s2, a0
    ld      s3, QSL_START(a1)
    ld      s4, QSL_END(a1)
    ld      a3, QSL_FIN(a1)
    li      a0, 0
    ld      t0, S_FLAGS(s2)
    slli    t1, t0, 52                     # SF_RESET in the sign bit
    bltz    t1, 9f
    beqz    a3, 1f
    ld      t1, S_NACKS(s2)
    bltz    t1, 1f
    ori     t0, t0, SF_FIN_LOST
    sd      t0, S_FLAGS(s2)
1:  ld      t0, S_ACKED(s2)
    bgeu    s3, t0, 2f
    mv      s3, t0
2:  bgeu    s3, s4, 9f
    addi    a0, s2, S_NLOST
    sd      s3, FL(sp)
    sd      s4, (FL + 8)(sp)
    li      t0, S_LOST_CAP
    sd      t0, (FL + 16)(sp)
    addi    a1, sp, FL
    call    quic_ranges_add
9:  LEAVE   32
END_FUNCTION quic_stream_lost

/* quic_stream_reset_acked(flags): mark the sending half terminal after a RESET_STREAM ACK. */
LOCAL_FUNCTION quic_stream_reset_acked
    UNWIND_END_PROLOGUE
    ld      t0, 0(a0)
    ori     t0, t0, SF_FIN_ACKED
    sd      t0, 0(a0)
    li      a0, QUIC_OK
    ret
END_FUNCTION quic_stream_reset_acked

/* quic_ranges_add(list, request) -> status. The request holds start, end, capacity. */
LOCAL_FUNCTION quic_ranges_add
    UNWIND_END_PROLOGUE
    ld      a6, 16(a1)
    li      a7, 4
    beq     a6, a7, 1f
    li      a7, 6
    bne     a6, a7, 9f
1:  lbu     a3, 0(a0)
    bltu    a6, a3, 9f
    ld      a2, 8(a1)
    ld      a1, 0(a1)
    bltu    a2, a1, 9f
    addi    a4, a0, 8
    slli    a5, a3, 4
    add     a5, a4, a5                     # end of active entries
2:  beq     a4, a5, 5f
    ld      t0, 8(a4)
    bgeu    t0, a1, 3f
    addi    a4, a4, 16
    j       2b
3:  ld      a7, 0(a4)
    bltu    a2, a7, 5f
    bgeu    a7, a1, 31f
    mv      a1, a7
31: bgeu    a2, t0, 32f
    mv      a2, t0
32: addi    a6, a4, 16                     # first slot after the splice
4:  beq     a6, a5, 7f
    ld      a7, 0(a6)
    bltu    a2, a7, 7f
    ld      t0, 8(a6)
    bgeu    a2, t0, 41f
    mv      a2, t0
41: addi    a6, a6, 16
    addi    a3, a3, -1
    j       4b
5:  beq     a3, a6, 6f
    addi    a3, a3, 1
    mv      a6, a5
51: beq     a6, a4, 8f
    addi    a6, a6, -16
    ld      a7, 0(a6)
    ld      t0, 8(a6)
    sd      a7, 16(a6)
    sd      t0, 24(a6)
    j       51b
6:  li      a7, 4
    bne     a6, a7, 10f
    bne     a4, a5, 61f
    addi    a4, a4, -16
61: ld      a7, -16(a5)
    bgeu    a7, a1, 62f
    mv      a1, a7
62: ld      t0, -8(a5)
    bgeu    a2, t0, 63f
    mv      a2, t0
63: addi    a3, a4, -8
    sub     a3, a3, a0
    srli    a3, a3, 4
    addi    a3, a3, 1
    mv      a6, a5
7:  addi    a7, a4, 16
    beq     a7, a6, 8f
71: beq     a7, a5, 8f
    bne     a6, a5, 72f
    addi    a6, a6, -16                    # duplicate the old last entry in the vacated tail
72: ld      t0, 0(a6)
    sd      t0, 0(a7)
    ld      t0, 8(a6)
    sd      t0, 8(a7)
    addi    a6, a6, 16
    addi    a7, a7, 16
    j       71b
8:  sd      a1, 0(a4)
    sd      a2, 8(a4)
    sb      a3, 0(a0)
    li      a0, QUIC_OK
    ret
9:  li      a0, QUIC_INVALID_ARGUMENT
    ret
10: li      a0, QUIC_BUFFER_TOO_SMALL
    ret
END_FUNCTION quic_ranges_add

/* quic_ranges_remove(list, selection) -> status: selection holds index, then capacity. */
LOCAL_FUNCTION quic_ranges_remove
    UNWIND_END_PROLOGUE
    lbu     a4, 0(a0)
    ld      a2, 0(a1)
    ld      a3, 8(a1)
    bltu    a3, a4, 3f
    bgeu    a2, a4, 3f
    addi    a5, a0, 8
1:  addi    a6, a2, 1
    bgeu    a6, a4, 2f
    slli    a7, a6, 4
    add     a7, a5, a7
    ld      a3, 0(a7)
    sd      a3, -16(a7)
    ld      a3, 8(a7)
    sd      a3, -8(a7)
    mv      a2, a6
    j       1b
2:  addi    a4, a4, -1
    sb      a4, 0(a0)
    li      a0, 0
    ret
3:  li      a0, QUIC_INVALID_ARGUMENT
    ret
END_FUNCTION quic_ranges_remove

/* ---------------------------------------------------------------- Frames of the peer */

/*
 * quic_peer_stream(state, request, outcome) -> 0.
 * Request: connection offset, stream ID. Outcome: transport error, stream
 * offset (zero when ignored or rejected). Open missing peer streams in
 * order. Each successful allocation installs the new head, so the final
 * index directly identifies the requested stream (RFC 9000 section 3.2).
 */
LOCAL_FUNCTION quic_peer_stream
    ENTER   32
    mv      s6, a0
    mv      s5, a2
    ld      t0, 0(a1)
    ld      s2, 8(a1)
    add     s1, s6, t0
    sd      t0, FL(sp)
    li      a3, 0
    andi    a4, s2, 2
    bnez    a4, 1f
    addi    a2, a1, 8
    li      a1, C_STREAM_HEAD
    add     a1, s1, a1
    addi    a3, sp, FL + 8
    call    quic_stream_find
    ld      a3, (FL + 8)(sp)
    li      a4, NONE
    bne     a3, a4, 9f
    li      a3, 0
    andi    a4, s2, 1
    ld      a5, C_ROLE(s1)
    srli    s3, s2, 2
    addi    s1, s1, 2040
    bne     a4, a5, 2f
    ld      a4, (C_LOCAL_OPEN - 2040)(s1)
    bltu    s3, a4, 9f
    li      a0, ERR_STREAM_STATE
    j       9f
1:  li      a0, ERR_STREAM_LIMIT
    j       9f
2:  ld      a4, (C_PEER_MAX - 2040)(s1)
    bgeu    s3, a4, 1b
    ld      s4, (C_PEER_OPEN - 2040)(s1)
    bltu    s3, s4, 9f
    andi    s2, s2, 1
3:  slli    a0, s4, 2
    or      a0, a0, s2
    sd      a0, (FL + 8)(sp)
    sd      zero, (FL + 16)(sp)
    mv      a0, s6
    addi    a1, sp, FL
    call    quic_stream_new
    bnez    a0, 8f
    addi    s4, s4, 1
    sd      s4, (C_PEER_OPEN - 2040)(s1)
    bgeu    s3, s4, 3b
    ld      a3, (C_STREAM_HEAD - 2040)(s1)
    li      a4, S_SIZE
    mul     a3, a3, a4
    ld      a4, ST_STREAM_OFF(s6)
    add     a3, a3, a4
    j       9f
8:  li      a0, ERR_INTERNAL
    li      a3, 0
9:  sd      a0, 0(s5)
    sd      a3, 8(s5)
    li      a0, 0
    LEAVE   32
END_FUNCTION quic_peer_stream
/* Keep the linked receive limit checker at its published address. */
.space 16

/*
 * quic_rx_limits(stream, connection, receive, transport_error) -> 0.
 * The request holds the exclusive end and the final-size declaration flag.
 * Check both flow-control limits before committing the new high-water marks.
 */
LOCAL_FUNCTION quic_rx_limits
    UNWIND_END_PROLOGUE
    ld      a4, 0(a2)                     # exclusive end
    srli    t0, a4, 62
    bnez    t0, 6f
    ld      a5, 8(a2)                     # final-size declaration
    ld      a6, S_RX_FINAL(a0)
    bltu    a6, a4, 7f
    ld      a7, S_RX_SEEN(a0)
    beqz    a5, 2f
    li      t0, -1
    beq     a6, t0, 1f
    bne     a4, a6, 7f
1:  bltu    a4, a7, 7f
2:  ld      t0, S_RX_MAX(a0)
    bltu    t0, a4, 6f
    bgeu    a7, a4, 3f
    sub     t0, a4, a7
    addi    t1, a1, 2047
    ld      t2, (C_RX_SEEN - 2047)(t1)
    add     t0, t0, t2
    bltu    t0, t2, 6f
    ld      t2, (C_RX_MAX - 2047)(t1)
    bltu    t2, t0, 6f
    sd      a4, S_RX_SEEN(a0)
    sd      t0, (C_RX_SEEN - 2047)(t1)
3:  li      t0, 0
    beqz    a5, 9f
    sd      a4, S_RX_FINAL(a0)
    j       9f
6:  li      t0, ERR_FLOW_CONTROL
    j       9f
7:  li      t0, ERR_FINAL_SIZE
9:  sd      t0, 0(a3)
    li      a0, 0
    ret
END_FUNCTION quic_rx_limits

/*
 * quic_on_stream_frame(id, offset, data, len, fin) -> 0 or the error code: a
 * STREAM frame. Its bytes past those delivered join the segments of the
 * stream, in order, overlaps cut.
 * s2 stream, s3 offset, s4 data, s5 len, s6 fin, s7 end, s8 id.
 */
LOCAL_FUNCTION quic_on_stream_frame
    ENTER   32
    mv      s3, a1
    mv      s4, a2
    mv      s5, a3
    mv      s6, a4
    add     s7, s3, s5
    bltu    s7, s3, 7f
    li      t0, 1
    slli    t0, t0, 62
    bgeu    s7, t0, 7f
    sub     a1, s1, s9
    sd      a1, 112(sp)
    sd      a0, 120(sp)
    mv      a0, s9
    addi    a1, sp, 112
    addi    a2, sp, 128
    call    quic_peer_stream
    ld      a0, 128(sp)
    ld      a1, 136(sp)
    beqz    a1, 99f
    add     s2, s9, a1
    ld      t0, S_FLAGS(s2)
    andi    t0, t0, SF_RX_DONE
    bnez    t0, 9f                          # reset: late data is not heard
    sd      s7, 112(sp)
    sd      s6, (FL + 8)(sp)
    mv      a0, s2
    mv      a1, s1
    addi    a2, sp, 112
    addi    a3, sp, FL + 16
    call    quic_rx_limits
    ld      a0, (FL + 16)(sp)
    bnez    a0, 99f
    ld      t0, S_RX_DONE(s2)               # drop what is delivered
    bgeu    s3, t0, 2f
    sub     t1, t0, s3
    bgeu    t1, s5, 9f
    add     s4, s4, t1
    sub     s5, s5, t1
    mv      s3, t0
2:  beqz    s5, 9f
    mv      a0, s2
    mv      a1, s3
    mv      a2, s4
    mv      a3, s5
    call    quic_segment_add
    j       99f
7:  li      a0, ERR_FLOW_CONTROL
    j       99f
9:  li      a0, 0
99: LEAVE   32
END_FUNCTION quic_on_stream_frame

/*
 * quic_segment_add(stream, offset, data, len) -> 0, or ERR_INTERNAL when the
 * heap has no room: the bytes not held yet go into new segments in order.
 * s2 stream, s3 offset, s4 data, s5 end, s6 the link to the next segment,
 * s7 the segment there, s8 the end of the new segment.
 */
LOCAL_FUNCTION quic_segment_add
    ENTER   COPY_LOCALS + HEAP_ALLOC_LOCALS
    mv      s2, a0
    mv      s3, a1
    mv      s4, a2
    add     s5, a1, a3
    addi    s6, s2, S_RX_HEAD
1:  bgeu    s3, s5, 8f
    ld      s7, 0(s6)
    beqz    s7, 3f
    add     t0, s9, s7
    ld      t1, R_OFFSET(t0)
    ld      t2, R_LEN(t0)
    add     t2, t1, t2
    bltu    s3, t2, 2f
    addi    s6, t0, R_NEXT                  # this segment ends before: on
    j       1b
2:  bgeu    s3, t1, 21f
    mv      s8, t1                          # a new segment before it, up to its start
    bgeu    s5, t1, 4f
    mv      s8, s5
    j       4f
21: sub     t3, t2, s3                      # inside it: skip what it holds
    add     s3, s3, t3
    add     s4, s4, t3
    addi    s6, t0, R_NEXT
    j       1b
3:  mv      s8, s5                          # past every segment
4:  sub     a0, s8, s3
    addi    a0, a0, R_DATA
    HEAP_ALLOC COPY_LOCALS
    beqz    a0, 7f
    add     t0, s9, a0
    sd      s7, R_NEXT(t0)
    sd      s3, R_OFFSET(t0)
    sub     t1, s8, s3
    sd      t1, R_LEN(t0)
    sd      a0, 0(s6)
    addi    s6, t0, R_NEXT
    addi    a0, t0, R_DATA
    mv      a1, s4
    mv      a2, t1
    COPY_BYTES 0
    sub     t1, s8, s3
    add     s4, s4, t1
    mv      s3, s8
    j       1b
7:  li      a0, ERR_INTERNAL
    j       9f
8:  li      a0, 0
9:  LEAVE   COPY_LOCALS + HEAP_ALLOC_LOCALS
END_FUNCTION quic_segment_add

/*
 * quic_on_reset_stream(id, code, final) -> 0 or the error code: the peer reset
 * its side: the final size is checked and counted, the segments go, and the
 * application hears STREAM_RESET with the code.
 */
LOCAL_FUNCTION quic_on_reset_stream
    ENTER   32
    mv      s5, a1
    mv      s6, a2
    sub     a1, s1, s9
    sd      a1, 112(sp)
    sd      a0, 120(sp)
    mv      a0, s9
    addi    a1, sp, 112
    addi    a2, sp, 128
    call    quic_peer_stream
    ld      a0, 128(sp)
    ld      a1, 136(sp)
    beqz    a1, 99f
    add     s2, s9, a1
    ld      t0, S_FLAGS(s2)
    andi    t0, t0, SF_RX_DONE
    bnez    t0, 9f
    sd      s6, 112(sp)
    li      t0, 1
    sd      t0, (FL + 8)(sp)
    mv      a0, s2
    mv      a1, s1
    addi    a2, sp, 112
    addi    a3, sp, FL + 16
    call    quic_rx_limits
    ld      a0, (FL + 16)(sp)
    bnez    a0, 99f
    sd      s5, S_RESET_CODE(s2)
    ld      t0, S_RX_DONE(s2)               # the bytes never delivered count as delivered
    sub     t1, s6, t0
    LDX     t2, s1, C_RX_DONE
    add     t2, t2, t1
    SDX     t2, s1, C_RX_DONE
    sd      s6, S_RX_DONE(s2)
    ld      t0, S_FLAGS(s2)
    ORV     t0, (SF_RX_DONE | SF_TELL_RESET)
    BICV    t0, SF_TELL_FIN
    sd      t0, S_FLAGS(s2)
    mv      a0, s9
    addi    a1, sp, 136
    call    quic_stream_drop_rx
9:  li      a0, 0
99: LEAVE   32
END_FUNCTION quic_on_reset_stream

/* quic_on_stop_sending(state, request, outcome) -> status.
 * Forward the connection offset and ID, saving the application error across the call. */
LOCAL_FUNCTION quic_on_stop_sending
    ENTER   0, 0, 1
    mv      s1, a0
    mv      s2, a2
    ld      s3, 16(a1)
    call    quic_peer_stream
    ld      a1, 8(s2)
    beqz    a1, 99f
    add     a1, s1, a1
    ld      t0, S_FLAGS(a1)
    mv      t1, t0
    ANDV    t1, SF_RESET
    bnez    t1, 99f
    sd      s3, S_RESET_CODE(a1)
    sd      s3, S_APP_CODE(a1)
    ORV     t0, (SF_RESET | SF_RESET_SEND)
    mv      t1, t0
    ANDV    t1, SF_TOLD_RESET
    bnez    t1, 1f
    ori     t0, t0, SF_TELL_RESET
1:  sd      t0, S_FLAGS(a1)
    mv      a0, s1
    addi    a1, s2, 8
    call    quic_stream_drop
99: LEAVE   0, 0, 1
END_FUNCTION quic_on_stop_sending

/* quic_on_max_stream_data(state, request, outcome) -> status.
 * Forward the connection offset and ID, saving the send limit across the call. */
LOCAL_FUNCTION quic_on_max_stream_data
    ENTER   0, 0, 1
    mv      s1, a0
    mv      s2, a2
    ld      s3, 16(a1)
    call    quic_peer_stream
    ld      a1, 8(s2)
    beqz    a1, 99f
    add     a1, s1, a1
    ld      a2, S_TX_MAX(a1)
    sltu    a3, a2, s3
    neg     a3, a3
    xor     a4, a2, s3
    and     a4, a4, a3
    xor     a2, a2, a4
    sd      a2, S_TX_MAX(a1)
99: LEAVE   0, 0, 1
END_FUNCTION quic_on_max_stream_data

/* ---------------------------------------------------------------- What the application hears */

/*
 * quic_stream_tell(stream) -> 1 when the stream is over and freed; else 0
 * after STREAM_OPENED, STREAM_DATA of the bytes in order, STREAM_FIN,
 * STREAM_RESET and STREAM_ACKED go out while the action room allows; new
 * credit is given.
 * s1 the connection. s2 stream, s3 the next segment.
 */
LOCAL_FUNCTION quic_stream_tell
    ENTER   COPY_LOCALS + HEAP_FREE_LOCALS + 32
    mv      s2, a0
    ld      t0, S_FLAGS(s2)
    andi    t0, t0, SF_TELL_OPEN
    beqz    t0, 1f
    ld      t0, S_ID(s2)
    li      t1, -1
    bne     t0, t1, 11f
    ld      t0, S_FLAGS(s2)
    andi    t0, t0, SF_LOCAL
    beqz    t0, 1f
11: ld      a0, SC_ACTIONS(s10)
    addi    a1, s10, SC_RESERVE
    addi    a2, s10, SC_ROOM
    call    quic_room
    ld      a0, SC_ROOM(s10)
    li      t0, QUIC_ACT_OPENED_SIZE
    bltu    a0, t0, 8f
    li      a0, QUIC_ACTION_STREAM_OPENED
    li      a1, QUIC_ACT_OPENED_SIZE
    APPEND_ACTION (FL + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mv      s3, a0
    mv      a0, s9
    mv      a1, s2
    addi    a2, s3, QUIC_ACT_STREAM
    call    quic_stream_handle
    mv      a0, s9
    mv      a1, s1
    addi    a2, s3, QUIC_ACT_S_CONN
    call    quic_conn_handle
    ld      t0, S_TAG(s2)
    sd      t0, QUIC_ACT_S_TAG(s3)
    ld      t0, S_FLAGS(s2)
    andi    t0, t0, ~SF_TELL_OPEN
    sd      t0, S_FLAGS(s2)
1:  ld      t0, S_FLAGS(s2)                 # data in order
    andi    t0, t0, SF_TELL_OPEN
    bnez    t0, 8f
2:  ld      s3, S_RX_HEAD(s2)
    beqz    s3, 4f
    add     s4, s9, s3
    ld      t0, R_OFFSET(s4)
    ld      t1, S_RX_DONE(s2)
    bne     t0, t1, 4f
    ld      a0, SC_ACTIONS(s10)
    addi    a1, s10, SC_RESERVE
    addi    a2, s10, SC_ROOM
    call    quic_room
    ld      a0, SC_ROOM(s10)
    li      t0, (QUIC_ACT_S_DATA + 8)
    bgeu    t0, a0, 8f
    sub     s5, a0, t0
    ld      s6, R_LEN(s4)
    bgeu    s5, s6, 21f                     # the bytes that fit
    mv      s6, s5
21: addi    a1, s6, (QUIC_ACT_S_DATA + 7)
    andi    a1, a1, -8
    li      a0, QUIC_ACTION_STREAM_DATA
    APPEND_ACTION (FL + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mv      s7, a0
    mv      a0, s9
    mv      a1, s2
    addi    a2, s7, QUIC_ACT_STREAM
    call    quic_stream_handle
    sd      s6, QUIC_ACT_S_COUNT(s7)
    addi    a0, s7, QUIC_ACT_S_DATA
    addi    a1, s4, R_DATA
    mv      a2, s6
    COPY_BYTES 0
    ld      t0, S_RX_DONE(s2)
    add     t0, t0, s6
    sd      t0, S_RX_DONE(s2)
    LDX     t0, s1, C_RX_DONE
    add     t0, t0, s6
    SDX     t0, s1, C_RX_DONE
    ld      t1, R_LEN(s4)
    bltu    s6, t1, 3f
    ld      t0, R_NEXT(s4)                  # the whole segment went
    sd      t0, S_RX_HEAD(s2)
    mv      a0, s3
    HEAP_FREE COPY_LOCALS
    j       2b
3:  sub     t1, t1, s6                      # part of it: move the rest down
    sd      t1, R_LEN(s4)
    ld      t0, R_OFFSET(s4)
    add     t0, t0, s6
    sd      t0, R_OFFSET(s4)
    addi    a0, s4, R_DATA
    add     a1, a0, s6
    mv      a2, t1
    MOVE_BYTES_FORWARD
    j       8f
4:  ld      t0, S_FLAGS(s2)                 # FIN
    mv      t1, t0
    ANDV    t1, (SF_TOLD_FIN | SF_TOLD_RESET)
    bnez    t1, 5f
    ld      t1, S_RX_FINAL(s2)
    ld      t2, S_RX_DONE(s2)
    bne     t1, t2, 5f
    ld      a0, SC_ACTIONS(s10)
    addi    a1, s10, SC_RESERVE
    addi    a2, s10, SC_ROOM
    call    quic_room
    ld      a0, SC_ROOM(s10)
    li      t0, QUIC_ACT_FIN_SIZE
    bltu    a0, t0, 8f
    li      a0, QUIC_ACTION_STREAM_FIN
    li      a1, QUIC_ACT_FIN_SIZE
    APPEND_ACTION (FL + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mv      s3, a0
    mv      a0, s9
    mv      a1, s2
    addi    a2, s3, QUIC_ACT_STREAM
    call    quic_stream_handle
    ld      t0, S_FLAGS(s2)
    ORV     t0, (SF_TOLD_FIN | SF_RX_DONE)
    sd      t0, S_FLAGS(s2)
5:  ld      t0, S_FLAGS(s2)                 # RESET
    andi    t0, t0, SF_TELL_RESET
    beqz    t0, 6f
    ld      a0, SC_ACTIONS(s10)
    addi    a1, s10, SC_RESERVE
    addi    a2, s10, SC_ROOM
    call    quic_room
    ld      a0, SC_ROOM(s10)
    li      t0, QUIC_ACT_RESET_SIZE
    bltu    a0, t0, 8f
    li      a0, QUIC_ACTION_STREAM_RESET
    li      a1, QUIC_ACT_RESET_SIZE
    APPEND_ACTION (FL + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mv      s3, a0
    mv      a0, s9
    mv      a1, s2
    addi    a2, s3, QUIC_ACT_STREAM
    call    quic_stream_handle
    ld      t0, S_RESET_CODE(s2)
    sd      t0, QUIC_ACT_S_CODE(s3)
    ld      t0, S_FLAGS(s2)
    andi    t0, t0, ~SF_TELL_RESET
    ORV     t0, SF_TOLD_RESET
    sd      t0, S_FLAGS(s2)
6:  ld      t0, S_ACKED(s2)                 # bytes the peer acknowledged
    ld      t1, S_ACK_TOLD(s2)
    beq     t0, t1, 61f
    ld      a0, SC_ACTIONS(s10)
    addi    a1, s10, SC_RESERVE
    addi    a2, s10, SC_ROOM
    call    quic_room
    ld      a0, SC_ROOM(s10)
    li      t0, QUIC_ACT_ACKED_SIZE
    bltu    a0, t0, 8f
    li      a0, QUIC_ACTION_STREAM_ACKED
    li      a1, QUIC_ACT_ACKED_SIZE
    APPEND_ACTION (FL + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mv      s3, a0
    mv      a0, s9
    mv      a1, s2
    addi    a2, s3, QUIC_ACT_STREAM
    call    quic_stream_handle
    ld      t0, S_ACKED(s2)
    ld      t1, S_ACK_TOLD(s2)
    sub     t1, t0, t1
    sd      t1, QUIC_ACT_S_COUNT(s3)
    sd      t0, S_ACK_TOLD(s2)
61: addi    a0, s9, ST_CONFIG
    mv      a1, s1
    mv      a2, s2
    call    quic_stream_credit
    ld      t0, S_FLAGS(s2)                 # over both ways?
    andi    t1, t0, SF_FIN_ACKED
    beqz    t1, 8f
    andi    t1, t0, SF_RX_DONE
    beqz    t1, 8f
    mv      t1, t0
    ANDV    t1, (SF_TOLD_FIN | SF_TOLD_RESET)
    beqz    t1, 8f
    andi    t1, t0, (SF_TELL_RESET | SF_RESET_SEND | SF_STOP_SEND)
    bnez    t1, 8f
    andi    t1, t0, SF_LOCAL
    bnez    t1, 7f
    LDX     t0, s1, C_PEER_DONE             # a stream of the peer is over: room for one more
    addi    t0, t0, 1
    SDX     t0, s1, C_PEER_DONE
    CFG     t1, QUIC_CFG_MAX_STREAMS
    add     t1, t1, t0
    LDX     t2, s1, C_PEER_MAX
    bgeu    t2, t1, 7f
    SDX     t1, s1, C_PEER_MAX
    ld      t0, C_FLAGS(s1)
    ori     t0, t0, CF_MAX_STREAMS
    sd      t0, C_FLAGS(s1)
7:  sub     t0, s2, s9
    sd      t0, FL(sp)
    addi    a1, sp, FL
    mv      a0, s9
    call    quic_stream_free
    li      a0, 1
    j       9f
8:  li      a0, 0
9:  LEAVE   COPY_LOCALS + HEAP_FREE_LOCALS + 32
END_FUNCTION quic_stream_tell

/*
 * quic_stream_credit(config, connection, stream) -> status.
 * Update the receive limits (RFC 9000 §§4.1–4.2).
 */
LOCAL_FUNCTION quic_stream_credit
    UNWIND_END_PROLOGUE
    li      a7, -1
    srli    a3, a7, 2
    ld      t0, S_FLAGS(a2)
    andi    t1, t0, SF_RX_DONE
    bnez    t1, 1f
    ld      t1, S_RX_FINAL(a2)
    bne     t1, a7, 1f
    ld      t1, QUIC_CFG_STREAM_DATA(a0)
    ld      t2, S_RX_DONE(a2)
    ld      a4, S_RX_MAX(a2)
    sub     a5, a4, t2
    srli    a6, t1, 1
    bltu    a6, a5, 1f
    add     t2, t2, t1
    bgeu    a3, t2, 2f
    mv      t2, a3
2:  bgeu    a4, t2, 1f
    sd      t2, S_RX_MAX(a2)
    li      a7, SF_MSD
    or      t0, t0, a7
    sd      t0, S_FLAGS(a2)
1:  ld      t1, QUIC_CFG_MAX_DATA(a0)
    addi    a7, a1, 2040
    ld      t2, (C_RX_DONE - 2040)(a7)
    ld      a4, (C_RX_MAX - 2040)(a7)
    sub     a5, a4, t2
    srli    a6, t1, 1
    bltu    a6, a5, 9f
    add     t2, t2, t1
    bgeu    a3, t2, 3f
    mv      t2, a3
3:  bgeu    a4, t2, 9f
    sd      t2, (C_RX_MAX - 2040)(a7)
    ld      t0, C_FLAGS(a1)
    ori     t0, t0, CF_MAX_DATA
    sd      t0, C_FLAGS(a1)
9:  li      a0, QUIC_OK
    ret
END_FUNCTION quic_stream_credit

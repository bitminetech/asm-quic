/*
 * Bidirectional streams (RFC 9000 sections 2, 3 and 4): slots, the send queue
 * with its acknowledged and lost ranges, the receive segments, flow control,
 * and what the application hears. x19 the connection, where a function uses it.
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
    mov     x27, x0
    mov     x21, x1
    ldr     x9, [x27, #ST_STREAM_OFF]
    add     x22, x27, x9
    mov     x0, x22
    add     x1, x27, #ST_STREAM_COUNT
    mov     x9, #S_SIZE
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      quic_alloc_slot
    cbnz    x0, 9f
    ldr     x19, [x21, #QSN_CONN]
    add     x19, x27, x19
    ldr     x9, [sp, #104]
    add     x22, x22, x9
    sub     x9, x19, x27
    str     x9, [sp, #96]
    add     x0, x27, #ST_CONN_OFF
    add     x1, sp, #96
    add     x2, sp, #104
    bl      quic_conn_index
    ldr     x0, [sp, #104]
    str     x0, [x22, #S_CONN]
    ldr     w9, [x19, #C_GEN]
    str     x9, [x22, #S_CONN_GEN]
    ldp     x20, x10, [x21, #QSN_ID]
    stp     x20, x10, [x22, #S_ID]
    cmn     x20, #1
    cset    x21, eq
    orr     x9, x21, #SF_TELL_OPEN
    str     x9, [x22, #S_FLAGS]
    mov     x9, #NONE
    str     x9, [x22, #S_RX_FINAL]
    ldr     x9, [x27, #(ST_CONFIG + QUIC_CFG_STREAM_DATA)]
    str     x9, [x22, #S_RX_MAX]
    ldr     x9, [x19, #C_P_SD_LOCAL]        /* the peer's limit for streams it opened */
    ldr     x10, [x19, #C_P_SD_REMOTE]      /* and for streams we opened */
    csel    x9, x10, x9, eq
    str     x9, [x22, #S_TX_MAX]
    ldr     x9, [x19, #C_STREAM_HEAD]
    str     x9, [x22, #S_NEXT]
    sub     x9, x22, x27
    str     x9, [sp, #96]
    add     x0, x27, #ST_STREAM_OFF
    add     x1, sp, #96
    add     x2, sp, #104
    bl      quic_stream_index
    ldr     x0, [sp, #104]
    str     x0, [x19, #C_STREAM_HEAD]
    mov     x0, #0
9:  LEAVE   CONN_PTR_LOCALS
END_FUNCTION quic_stream_new

/*
 * quic_stream_free(state, offset): its chunks and segments go, it leaves the list of
 * its connection, and the slot is free.
 */
LOCAL_FUNCTION quic_stream_free
    ENTER   STREAM_PTR_LOCALS + HEAP_FREE_LOCALS
    mov     x27, x0
    ldr     x20, [x1]
    add     x20, x27, x20
    add     x1, x20, #S_CONN                /* borrow the slot's index word */
    add     x0, x27, #ST_CONN_OFF
    add     x2, sp, #104
    bl      quic_conn_at
    ldr     x0, [sp, #104]
    add     x0, x27, x0
    mov     x21, x0
1:  ldr     x0, [x20, #S_Q_HEAD]
    cbz     x0, 2f
    add     x9, x27, x0
    ldr     x9, [x9, #Q_NEXT]
    str     x9, [x20, #S_Q_HEAD]
    HEAP_FREE STREAM_PTR_LOCALS
    b       1b
2:  ldr     x0, [x20, #S_RX_HEAD]
    cbz     x0, 3f
    add     x9, x27, x0
    ldr     x9, [x9, #R_NEXT]
    str     x9, [x20, #S_RX_HEAD]
    HEAP_FREE STREAM_PTR_LOCALS
    b       2b
3:  /* Unlink using the stream table index. */
    sub     x9, x20, x27
    str     x9, [sp, #96]
    add     x0, x27, #ST_STREAM_OFF
    add     x1, sp, #96
    add     x2, sp, #104
    bl      quic_stream_index
    ldr     x22, [sp, #104]
    ldr     x9, [x21, #C_STREAM_HEAD]
    cmp     x9, x22
    b.ne    4f
    ldr     x10, [x20, #S_NEXT]
    str     x10, [x21, #C_STREAM_HEAD]
    b       6f
4:  cmn     x9, #1
    b.eq    6f
    mov     x0, x9
    STREAM_PTR
    ldr     x9, [x0, #S_NEXT]
    cmp     x9, x22
    b.ne    4b
    ldr     x10, [x20, #S_NEXT]
    str     x10, [x0, #S_NEXT]
6:  str     wzr, [x20, #S_USED]
    mov     x0, #QUIC_OK
    LEAVE   STREAM_PTR_LOCALS + HEAP_FREE_LOCALS
END_FUNCTION quic_stream_free

/* quic_stream_find(state, head, id, offset): see docs/reference/streams.md. */
LOCAL_FUNCTION quic_stream_find
    UNWIND_END_PROLOGUE
    ldr     x4, [x0, #ST_STREAM_OFF]
    ldr     x5, [x1]
    ldr     x2, [x2]
    mov     x6, #S_SIZE
1:  cmn     x5, #1
    b.eq    2f
    madd    x5, x5, x6, x4
    add     x7, x0, x5
    ldr     x8, [x7, #S_ID]
    cmp     x8, x2
    b.eq    2f
    ldr     x5, [x7, #S_NEXT]
    b       1b
2:  str     x5, [x3]
    mov     x0, #0
    ret
END_FUNCTION quic_stream_find

/* quic_assign_ids(state, connection_offset): see docs/reference/streams.md. */
LOCAL_FUNCTION quic_assign_ids
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    add     x1, x0, x1
    ldr     x2, [x0, #ST_STREAM_OFF]
    add     x2, x0, x2
    ldr     x3, [x1, #C_LOCAL_OPEN]
    ldr     x4, [x1, #C_P_STREAMS]
    mov     x5, #S_SIZE
1:  cmp     x3, x4
    b.hs    4f
    ldr     x6, [x1, #C_STREAM_HEAD]
    mov     x7, #0
2:  cmn     x6, #1
    b.eq    3f
    madd    x8, x6, x5, x2
    ldr     x9, [x8, #S_ID]
    cmn     x9, #1
    b.ne    5f
    mov     x7, x8
5:  ldr     x6, [x8, #S_NEXT]
    b       2b
3:  cbz     x7, 4f
    ldr     x9, [x1, #C_ROLE]
    orr     x9, x9, x3, lsl #2
    str     x9, [x7, #S_ID]
    add     x3, x3, #1
    str     x3, [x1, #C_LOCAL_OPEN]
    b       1b
4:  mov     x0, #0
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
    mov     x23, x0
    mov     x20, x1
    mov     x21, x2
    add     x1, x0, #QUIC_EV_CONN
    mov     x0, x20
    add     x2, sp, #64
    bl      quic_conn
    ldr     x0, [sp, #64]
    cbz     x0, 7f
    add     x19, x20, x0
    ldr     x9, [x19, #C_STATE]
    cmp     x9, #CS_ACTIVE
    b.ne    7f
    mov     x9, #NONE
    ldr     x10, [x23, #QUIC_EV_OPEN_TAG]
    str     x9, [sp, #72]
    str     x10, [sp, #80]
    mov     x0, x20
    add     x1, sp, #64
    bl      quic_stream_new
    cbnz    x0, 7f
    mov     x0, x20
    add     x1, sp, #64
    bl      quic_assign_ids
    b       9f
7:  mov     x0, #QUIC_ACTION_STREAM_OPENED   /* no stream: handle 0 */
    add     x1, sp, #112
    mov     x9, #QUIC_ACT_OPENED_SIZE
    stp     x0, x9, [x1]
    mov     x0, x21
    add     x2, sp, #128
    bl      quic_action
    cbnz    x0, 9f
    ldr     x9, [sp, #128]
    add     x9, x21, x9
    ldr     x10, [x23, #QUIC_EV_CONN]
    str     x10, [x9, #QUIC_ACT_S_CONN]
    ldr     x10, [x23, #QUIC_EV_OPEN_TAG]
    str     x10, [x9, #QUIC_ACT_S_TAG]
9:  LEAVE   16 + 32, 0, 1
END_FUNCTION quic_on_open_stream

/*
 * quic_on_stream_write(event, state) -> status. The event and state are
 * disjoint. A successful call ignores an ineligible stream, queues the
 * data or resets the stream with code zero on exhaustion. Check the QUIC
 * offset limit before adding the byte count. Both copy spans are aligned.
 */
LOCAL_FUNCTION quic_on_stream_write
    ENTER   0, 0, 1
    mov     x19, x1
    mov     x23, x0
    add     x1, x0, #QUIC_EV_STREAM
    mov     x0, x19
    add     x2, sp, #64
    bl      quic_stream
    ldr     x0, [sp, #64]
    cbz     x0, 9f
    add     x20, x19, x0
    ldr     x9, [x20, #S_FLAGS]
    mov     x10, #(SF_FIN_WANT | SF_RESET)
    tst     x9, x10
    b.ne    9f
    ldr     x24, [x23, #QUIC_EV_WRITE_COUNT]
    cbz     x24, 9f
    ldr     x9, [x20, #S_WRITTEN]
    mov     x11, #0x3fffffffffffffff
    sub     x11, x11, x9
    cmp     x24, x11
    b.hi    8f
    ldr     x10, [x20, #S_Q_BASE]
    sub     x9, x9, x10
    add     x9, x9, x24
    ldr     x10, [x19, #(ST_CONFIG + QUIC_CFG_STREAM_QUEUE)]
    cmp     x9, x10
    b.hi    8f
    add     x0, x24, #Q_DATA
    str     x0, [sp, #80]
    mov     x0, x19
    add     x1, sp, #80
    add     x2, sp, #88
    bl      quic_heap_alloc
    ldr     x0, [sp, #88]
    cbz     x0, 8f
    mov     x21, x0
    add     x22, x19, x21
    str     xzr, [x22, #Q_NEXT]
    str     x24, [x22, #Q_LEN]
    add     x0, x22, #Q_DATA
    add     x1, x23, #QUIC_EV_WRITE_DATA
    str     x24, [sp, #80]
    add     x2, sp, #80
    bl      quic_copy
    ldr     x9, [x20, #S_Q_TAIL]
    cbz     x9, 1f
    add     x9, x19, x9
    str     x21, [x9, #Q_NEXT]
    b       2f
1:  str     x21, [x20, #S_Q_HEAD]
    ldr     x9, [x20, #S_WRITTEN]
    str     x9, [x20, #S_Q_BASE]
2:  str     x21, [x20, #S_Q_TAIL]
    ldr     x9, [x20, #S_WRITTEN]
    add     x9, x9, x24
    str     x9, [x20, #S_WRITTEN]
    b       9f
8:  mov     x0, x19
    add     x1, sp, #64
    add     x2, sp, #72
    str     xzr, [x2]
    bl      quic_stream_reset_local
9:  mov     x0, #0
    LEAVE   0, 0, 1
END_FUNCTION quic_on_stream_write
/* Preserve the next linked entry after removing the unaligned copy path. */
.space 64

/* quic_on_stream_close(event, state) -> status. Keep the zero lookup
 * status and set FIN_WANT only for a live handle. */
LOCAL_FUNCTION quic_on_stream_close
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    mov     x9, x0
    mov     x0, x1
    str     x0, [sp, #24]
    add     x1, x9, #QUIC_EV_STREAM
    add     x2, sp, #16
    bl      quic_stream
    ldp     x9, x10, [sp, #16]
    cbz     x9, 9f
    add     x10, x10, x9
    ldr     x9, [x10, #S_FLAGS]
    orr     x9, x9, #SF_FIN_WANT
    str     x9, [x10, #S_FLAGS]
9:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_on_stream_close
/* Preserve the entry alignment of the following stream handlers. */
.space 4

/* quic_on_stream_reset(event, state) -> status: the application resets the stream both ways with its code. */
LOCAL_FUNCTION quic_on_stream_reset
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #32]
    mov     x9, x0
    mov     x0, x1
    str     x0, [sp, #24]
    add     x1, x9, #QUIC_EV_STREAM
    add     x2, sp, #16
    bl      quic_stream
    ldr     x9, [sp, #16]
    cbz     x9, 9f
    ldr     x0, [sp, #24]
    add     x1, sp, #16
    ldr     x2, [sp, #32]
    add     x2, x2, #QUIC_EV_CODE
    bl      quic_stream_reset_local
9:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_on_stream_reset

/*
 * quic_stream_reset_local(state, stream_offset, code) -> status: RESET_STREAM and STOP_SENDING with
 * the code go out; the queue is dropped; the peer's data is no longer heard.
 * The application is not told.
 */
LOCAL_FUNCTION quic_stream_reset_local
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    add     x3, x0, x3
    ldr     x4, [x2]
    str     x4, [x3, #S_APP_CODE]
    ldr     x9, [x3, #S_FLAGS]
    tst     x9, #SF_RESET
    b.ne    9f
    mov     x10, #(SF_RESET | SF_RESET_SEND | SF_TOLD_RESET)
    orr     x9, x9, x10
    tst     x9, #SF_RX_DONE
    b.ne    1f
    mov     x10, #(SF_STOP_SEND | SF_RX_DONE)
    orr     x9, x9, x10
1:  bic     x9, x9, #(SF_TELL_RESET | SF_TELL_FIN)
    str     x9, [x3, #S_FLAGS]
    bl      quic_stream_drop
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_reset_local
/* Keep the next linked entry stable after reducing the frame. */
.space 16

/* quic_stream_drop(state, stream_offset) -> status. */
LOCAL_FUNCTION quic_stream_drop
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    add     x9, x0, x9
    stp     x0, x9, [sp, #16]
1:  ldr     x9, [sp, #24]
    ldr     x10, [x9, #S_Q_HEAD]
    cbz     x10, 2f
    ldr     x0, [sp, #16]
    add     x11, x0, x10
    ldr     x11, [x11, #Q_NEXT]
    str     x11, [x9, #S_Q_HEAD]
    str     x10, [sp, #32]
    add     x1, sp, #32
    bl      quic_heap_free
    b       1b
2:  str     xzr, [x9, #S_Q_TAIL]
    str     xzr, [x9, #S_NLOST]
    ldr     x10, [x9, #S_FLAGS]
    tst     x10, #SF_RX_DONE
    b.eq    3f
    ldr     x0, [sp, #16]
    sub     x10, x9, x0
    str     x10, [sp, #32]
    add     x1, sp, #32
    bl      quic_stream_drop_rx
3:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_drop
/* Keep the next linked entry stable after reducing the frame. */
.space 16

/* quic_stream_drop_rx(state, stream_offset) -> status. */
LOCAL_FUNCTION quic_stream_drop_rx
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    add     x9, x0, x9
    stp     x0, x9, [sp, #16]
1:  ldr     x9, [sp, #24]
    ldr     x10, [x9, #S_RX_HEAD]
    cbz     x10, 2f
    ldr     x0, [sp, #16]
    add     x11, x0, x10
    ldr     x11, [x11, #R_NEXT]
    str     x11, [x9, #S_RX_HEAD]
    str     x10, [sp, #32]
    add     x1, sp, #32
    bl      quic_heap_free
    b       1b
2:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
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
    mov     x19, x0
    ldp     x9, x21, [x1, #QSA_STREAM]
    ldp     x22, x3, [x1, #QSA_LENGTH]
    add     x20, x19, x9
    add     x22, x21, x22
    str     x9, [sp, #88]
    ldr     x9, [x20, #S_FLAGS]
    tst     x9, #SF_RESET
    b.ne    9f
    cbz     x3, 1f
    orr     x9, x9, #SF_FIN_SENT
    str     x9, [x20, #S_FLAGS]
    ldr     x10, [x20, #S_NACKS]
    orr     x10, x10, #(1 << 63)
    str     x10, [x20, #S_NACKS]
1:  add     x0, x20, #S_NACKS
    stp     x21, x22, [sp, #64]
    mov     x9, #S_ACKS_CAP
    str     x9, [sp, #80]
    add     x1, sp, #64
    bl      quic_ranges_add
    cmp     x0, #QUIC_BUFFER_TOO_SMALL
    b.ne    5f
    ldr     x9, [x20, #S_ACKED]
    cmp     x21, x9
    b.hi    2f
    cmp     x22, x9                        /* a contiguous ACK consumes no slot */
    csel    x9, x22, x9, hi
    str     x9, [x20, #S_ACKED]
    b       5f
2:  ldp     x9, x10, [x20, #(S_ACKS + 16 * (S_ACKS_CAP - 1))]
    cmp     x21, x9
    b.hs    3f                             /* omit the incoming latest range */
    mov     x21, x9                        /* retain the incoming range, omit the old latest */
    mov     x22, x10
    mov     w9, #(S_ACKS_CAP - 1)
    strb    w9, [x20, #S_NACKS]
    add     x0, x20, #S_NACKS
    add     x1, sp, #64
    bl      quic_ranges_add
3:  mov     x0, x19
    add     x1, sp, #88
    bl      quic_stream_advance
    mov     x0, x20
    add     x1, sp, #64
    stp     x21, x22, [x1, #QSL_START]
    str     xzr, [x1, #QSL_FIN]            /* FIN is acknowledged independently */
    bl      quic_stream_lost
    b       9f
5:  mov     x0, x19
    add     x1, sp, #88
    bl      quic_stream_advance
9:  mov     x0, #QUIC_OK
    LEAVE   0, 0, 2
END_FUNCTION quic_stream_acked

/*
 * quic_stream_advance(state, streamOffset) -> status. Consume the contiguous
 * ACK prefix, release fully acknowledged chunks and mark completed FINs.
 */
LOCAL_FUNCTION quic_stream_advance
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    add     x9, x0, x9
    stp     x0, x9, [sp, #16]
1:  ldr     x9, [sp, #24]
    ldrb    w10, [x9, #S_NACKS]
    cbz     w10, 3f
    ldp     x11, x12, [x9, #S_ACKS]
    ldr     x13, [x9, #S_ACKED]
    cmp     x11, x13
    b.hi    3f
    cmp     x12, x13
    csel    x13, x12, x13, hi
    str     x13, [x9, #S_ACKED]
    add     x0, x9, #S_NACKS
    mov     x1, #S_ACKS_CAP
    stp     xzr, x1, [sp, #32]
    add     x1, sp, #32
    bl      quic_ranges_remove
    b       1b
3:  ldr     x9, [sp, #24]
    ldr     x10, [x9, #S_Q_HEAD]
    cbz     x10, 5f
    ldr     x0, [sp, #16]
    add     x11, x0, x10
    ldr     x12, [x11, #Q_LEN]
    ldr     x13, [x9, #S_Q_BASE]
    add     x12, x13, x12
    ldr     x13, [x9, #S_ACKED]
    cmp     x12, x13
    b.hi    5f
    str     x12, [x9, #S_Q_BASE]
    ldr     x11, [x11, #Q_NEXT]
    str     x11, [x9, #S_Q_HEAD]
    cbnz    x11, 4f
    str     xzr, [x9, #S_Q_TAIL]
4:  str     x10, [sp, #32]
    add     x1, sp, #32
    bl      quic_heap_free
    b       3b
5:  ldr     x10, [x9, #S_NACKS]
    tbz     x10, #63, 9f
    ldr     x10, [x9, #S_ACKED]
    ldr     x11, [x9, #S_WRITTEN]
    cmp     x10, x11
    b.lo    9f
    ldr     x10, [x9, #S_FLAGS]
    orr     x10, x10, #SF_FIN_ACKED
    str     x10, [x9, #S_FLAGS]
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_advance
.space 16

/*
 * quic_stream_lost(stream, request) -> status. A STREAM frame was lost.
 * the part not yet acknowledged joins the lost ranges, and a FIN goes out again.
 */
LOCAL_FUNCTION quic_stream_lost
    ENTER   32
    mov     x20, x0
    ldp     x21, x22, [x1, #QSL_START]
    ldr     x3, [x1, #QSL_FIN]
    ldr     x9, [x20, #S_FLAGS]
    mov     x0, xzr
    tbnz    x9, #11, 9f                    /* SF_RESET */
    cbz     x3, 1f
    ldr     x10, [x20, #S_NACKS]
    tbnz    x10, #63, 1f
    orr     x9, x9, #SF_FIN_LOST
    str     x9, [x20, #S_FLAGS]
1:  ldr     x9, [x20, #S_ACKED]
    cmp     x21, x9
    csel    x21, x9, x21, lo
    cmp     x21, x22
    b.hs    9f
    add     x0, x20, #S_NLOST
    stp     x21, x22, [sp, #96]
    mov     x9, #S_LOST_CAP
    str     x9, [sp, #112]
    add     x1, sp, #96
    bl      quic_ranges_add
9:  LEAVE   32
END_FUNCTION quic_stream_lost

/* quic_stream_reset_acked(flags): mark the sending half terminal after a RESET_STREAM ACK. */
LOCAL_FUNCTION quic_stream_reset_acked
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    orr     x9, x9, #SF_FIN_ACKED
    str     x9, [x0]
    mov     x0, #QUIC_OK
    ret
END_FUNCTION quic_stream_reset_acked

/* quic_ranges_add(list, request) -> status. The request holds start, end, capacity. */
LOCAL_FUNCTION quic_ranges_add
    UNWIND_END_PROLOGUE
    ldr     x6, [x1, #16]
    cmp     x6, #4
    b.eq    1f
    cmp     x6, #6
    b.ne    9f
1:  ldrb    w3, [x0]
    cmp     x3, x6
    b.hi    9f
    ldr     x2, [x1, #8]
    ldr     x1, [x1]
    cmp     x1, x2
    b.hi    9f
    add     x4, x0, #8
    add     x5, x4, x3, lsl #4              /* end of active entries */
2:  cmp     x4, x5
    b.eq    5f
    ldr     x8, [x4, #8]
    cmp     x8, x1
    b.hs    3f
    add     x4, x4, #16
    b       2b
3:  ldr     x7, [x4]
    cmp     x7, x2
    b.hi    5f
    cmp     x7, x1
    csel    x1, x7, x1, lo
    cmp     x8, x2
    csel    x2, x8, x2, hi
    add     x6, x4, #16                    /* first slot after the splice */
4:  cmp     x6, x5
    b.eq    7f
    ldr     x7, [x6]
    cmp     x7, x2
    b.hi    7f
    ldr     x8, [x6, #8]
    cmp     x8, x2
    csel    x2, x8, x2, hi
    add     x6, x6, #16
    sub     x3, x3, #1
    b       4b
5:  cmp     x3, x6
    b.eq    6f
    add     x3, x3, #1
    mov     x6, x5
51: cmp     x6, x4
    b.eq    8f
    sub     x6, x6, #16
    ldr     x7, [x6]
    ldr     x8, [x6, #8]
    str     x7, [x6, #16]
    str     x8, [x6, #24]
    b       51b
6:  cmp     x6, #4
    b.ne    10f
    cmp     x4, x5
    b.ne    61f
    sub     x4, x4, #16
61: ldur    x7, [x5, #-16]
    cmp     x7, x1
    csel    x1, x7, x1, lo
    ldur    x8, [x5, #-8]
    cmp     x8, x2
    csel    x2, x8, x2, hi
    sub     x3, x4, #8
    sub     x3, x3, x0
    lsr     x3, x3, #4
    add     x3, x3, #1
    mov     x6, x5
7:  add     x7, x4, #16
    cmp     x7, x6
    b.eq    8f
71: cmp     x7, x5
    b.eq    8f
    cmp     x6, x5
    b.ne    72f
    sub     x6, x6, #16                    /* duplicate the old last entry in the vacated tail */
72: ldr     x8, [x6]
    str     x8, [x7]
    ldr     x8, [x6, #8]
    str     x8, [x7, #8]
    add     x6, x6, #16
    add     x7, x7, #16
    b       71b
8:  str     x1, [x4]
    str     x2, [x4, #8]
    strb    w3, [x0]
    mov     x0, #QUIC_OK
    ret
9:  mov     x0, #QUIC_INVALID_ARGUMENT
    ret
10: mov     x0, #QUIC_BUFFER_TOO_SMALL
    ret
END_FUNCTION quic_ranges_add

/* quic_ranges_remove(list, selection) -> status: selection holds index, then capacity. */
LOCAL_FUNCTION quic_ranges_remove
    UNWIND_END_PROLOGUE
    ldrb    w4, [x0]
    ldp     x2, x3, [x1]
    cmp     x4, x3
    b.hi    3f
    cmp     x2, x4
    b.hs    3f
    add     x5, x0, #8
1:  add     x6, x2, #1
    cmp     x6, x4
    b.hs    2f
    add     x7, x5, x6, lsl #4
    ldp     x3, x8, [x7]
    stp     x3, x8, [x7, #-16]
    mov     x2, x6
    b       1b
2:  sub     x4, x4, #1
    strb    w4, [x0]
    mov     x0, #0
    ret
3:  mov     x0, #QUIC_INVALID_ARGUMENT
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
    mov     x24, x0
    mov     x23, x2
    ldp     x9, x20, [x1]
    add     x19, x24, x9
    str     x9, [sp, #96]
    mov     x10, #0
    tbnz    x20, #1, 1f
    add     x2, x1, #8
    add     x1, x19, #C_STREAM_HEAD
    add     x3, sp, #104
    bl      quic_stream_find
    ldr     x10, [sp, #104]
    cmn     x10, #1
    b.ne    9f
    mov     x10, #0
    and     x9, x20, #1
    ldr     x11, [x19, #C_ROLE]
    lsr     x21, x20, #2
    cmp     x9, x11
    b.ne    2f
    ldr     x9, [x19, #C_LOCAL_OPEN]
    cmp     x21, x9
    b.lo    9f
    mov     x0, #ERR_STREAM_STATE
    b       9f
1:  mov     x0, #ERR_STREAM_LIMIT
    b       9f
2:  ldr     x11, [x19, #C_PEER_MAX]
    cmp     x21, x11
    b.hs    1b
    ldr     x22, [x19, #C_PEER_OPEN]
    cmp     x21, x22
    b.lo    9f
    and     x20, x20, #1
3:  orr     x9, x20, x22, lsl #2
    stp     x9, xzr, [sp, #104]
    mov     x0, x24
    add     x1, sp, #96
    bl      quic_stream_new
    cbnz    x0, 8f
    add     x22, x22, #1
    str     x22, [x19, #C_PEER_OPEN]
    cmp     x22, x21
    b.ls    3b
    ldr     x9, [x19, #C_STREAM_HEAD]
    mov     x10, #S_SIZE
    ldr     x11, [x24, #ST_STREAM_OFF]
    madd    x10, x9, x10, x11
    b       9f
8:  mov     x0, #ERR_INTERNAL
    mov     x10, #0
9:  stp     x0, x10, [x23]
    mov     x0, #0
    LEAVE   32
END_FUNCTION quic_peer_stream
/* Keep the linked receive limit checker at its published address. */
.space 32

/*
 * quic_rx_limits(stream, connection, receive, transport_error) -> 0.
 * The request holds the exclusive end and the final-size declaration flag.
 * Check both flow-control limits before committing the new high-water marks.
 */
LOCAL_FUNCTION quic_rx_limits
    UNWIND_END_PROLOGUE
    ldr     x4, [x2]                      /* exclusive end */
    mov     x5, #(1 << 62)
    cmp     x4, x5
    b.hs    6f
    ldr     x5, [x2, #8]                  /* final-size declaration */
    ldr     x6, [x0, #S_RX_FINAL]
    cmp     x4, x6
    b.hi    7f
    ldr     x7, [x0, #S_RX_SEEN]
    cbz     x5, 2f
    cmn     x6, #1
    b.eq    1f
    cmp     x4, x6
    b.ne    7f
1:  cmp     x4, x7
    b.lo    7f
2:  ldr     x8, [x0, #S_RX_MAX]
    cmp     x4, x8
    b.hi    6f
    cmp     x4, x7
    b.ls    3f
    sub     x7, x4, x7
    ldr     x8, [x1, #C_RX_SEEN]
    adds    x7, x7, x8
    b.cs    6f
    ldr     x8, [x1, #C_RX_MAX]
    cmp     x7, x8
    b.hi    6f
    str     x4, [x0, #S_RX_SEEN]
    str     x7, [x1, #C_RX_SEEN]
3:  mov     x7, #0
    cbz     x5, 9f
    str     x4, [x0, #S_RX_FINAL]
    b       9f
6:  mov     x7, #ERR_FLOW_CONTROL
    b       9f
7:  mov     x7, #ERR_FINAL_SIZE
9:  str     x7, [x3]
    mov     x0, #0
    ret
END_FUNCTION quic_rx_limits

/*
 * quic_on_stream_frame(id, offset, data, len, fin) -> 0 or the error code: a
 * STREAM frame. Its bytes past those delivered join the segments of the
 * stream, in order, overlaps cut.
 * x20 stream, x21 offset, x22 data, x23 len, x24 fin, x25 end, x26 id.
 */
LOCAL_FUNCTION quic_on_stream_frame
    ENTER   32
    mov     x21, x1
    mov     x22, x2
    mov     x23, x3
    mov     x24, x4
    adds    x25, x21, x23
    b.cs    7f
    mov     x9, #(1 << 62)
    cmp     x25, x9
    b.hs    7f
    sub     x9, x19, x27
    stp     x9, x0, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #112
    bl      quic_peer_stream
    ldp     x0, x20, [sp, #112]
    cbz     x20, 99f
    add     x20, x27, x20
    ldr     x9, [x20, #S_FLAGS]
    tst     x9, #SF_RX_DONE
    b.ne    9f                              /* reset: late data is not heard */
    stp     x25, x24, [sp, #96]
    mov     x0, x20
    mov     x1, x19
    add     x2, sp, #96
    add     x3, sp, #112
    bl      quic_rx_limits
    ldr     x0, [sp, #112]
    cbnz    x0, 99f
    ldr     x9, [x20, #S_RX_DONE]           /* drop what is delivered */
    cmp     x21, x9
    b.hs    2f
    sub     x10, x9, x21
    cmp     x10, x23
    b.hs    9f
    add     x22, x22, x10
    sub     x23, x23, x10
    mov     x21, x9
2:  cbz     x23, 9f
    mov     x0, x20
    mov     x1, x21
    mov     x2, x22
    mov     x3, x23
    bl      quic_segment_add
    b       99f
7:  mov     x0, #ERR_FLOW_CONTROL
    b       99f
9:  mov     x0, #0
99: LEAVE   32
END_FUNCTION quic_on_stream_frame

/*
 * quic_segment_add(stream, offset, data, len) -> 0, or ERR_INTERNAL when the
 * heap has no room: the bytes not held yet go into new segments in order.
 * x20 stream, x21 offset, x22 data, x23 end, x24 the link to the next segment,
 * x25 the segment there.
 */
LOCAL_FUNCTION quic_segment_add
    ENTER   COPY_LOCALS + HEAP_ALLOC_LOCALS
    mov     x20, x0
    mov     x21, x1
    mov     x22, x2
    add     x23, x1, x3
    add     x24, x20, #S_RX_HEAD
1:  cmp     x21, x23
    b.hs    8f
    ldr     x25, [x24]
    cbz     x25, 3f
    add     x9, x27, x25
    ldr     x10, [x9, #R_OFFSET]
    ldr     x11, [x9, #R_LEN]
    add     x11, x10, x11
    cmp     x21, x11
    b.lo    2f
    add     x24, x9, #R_NEXT                /* this segment ends before: on */
    b       1b
2:  cmp     x21, x10
    b.hs    21f
    cmp     x23, x10                        /* a new segment before it, up to its start */
    csel    x26, x23, x10, lo
    b       4f
21: sub     x12, x11, x21                   /* inside it: skip what it holds */
    add     x21, x21, x12
    add     x22, x22, x12
    add     x24, x9, #R_NEXT
    b       1b
3:  mov     x26, x23                        /* past every segment */
4:  sub     x0, x26, x21
    add     x0, x0, #R_DATA
    HEAP_ALLOC COPY_LOCALS
    cbz     x0, 7f
    add     x9, x27, x0
    str     x25, [x9, #R_NEXT]
    str     x21, [x9, #R_OFFSET]
    sub     x10, x26, x21
    str     x10, [x9, #R_LEN]
    str     x0, [x24]
    add     x24, x9, #R_NEXT
    add     x0, x9, #R_DATA
    mov     x1, x22
    mov     x2, x10
    COPY_BYTES 0
    sub     x10, x26, x21
    add     x22, x22, x10
    mov     x21, x26
    b       1b
7:  mov     x0, #ERR_INTERNAL
    b       9f
8:  mov     x0, #0
9:  LEAVE   COPY_LOCALS + HEAP_ALLOC_LOCALS
END_FUNCTION quic_segment_add

/*
 * quic_on_reset_stream(id, code, final) -> 0 or the error code: the peer reset
 * its side: the final size is checked and counted, the segments go, and the
 * application hears STREAM_RESET with the code.
 */
LOCAL_FUNCTION quic_on_reset_stream
    ENTER   32
    mov     x23, x1
    mov     x24, x2
    sub     x9, x19, x27
    stp     x9, x0, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #112
    bl      quic_peer_stream
    ldp     x0, x20, [sp, #112]
    cbz     x20, 99f
    add     x20, x27, x20
    ldr     x9, [x20, #S_FLAGS]
    tst     x9, #SF_RX_DONE
    b.ne    9f
    mov     x9, #1
    stp     x24, x9, [sp, #96]
    mov     x0, x20
    mov     x1, x19
    add     x2, sp, #96
    add     x3, sp, #112
    bl      quic_rx_limits
    ldr     x0, [sp, #112]
    cbnz    x0, 99f
    str     x23, [x20, #S_RESET_CODE]
    ldr     x9, [x20, #S_RX_DONE]           /* the bytes never delivered count as delivered */
    sub     x10, x24, x9
    ldr     x11, [x19, #C_RX_DONE]
    add     x11, x11, x10
    str     x11, [x19, #C_RX_DONE]
    str     x24, [x20, #S_RX_DONE]
    ldr     x9, [x20, #S_FLAGS]
    mov     x10, #(SF_RX_DONE | SF_TELL_RESET)
    orr     x9, x9, x10
    bic     x9, x9, #SF_TELL_FIN
    str     x9, [x20, #S_FLAGS]
    mov     x0, x27
    add     x1, sp, #120
    bl      quic_stream_drop_rx
9:  mov     x0, #0
99: LEAVE   32
END_FUNCTION quic_on_reset_stream

/* quic_on_stop_sending(state, request, outcome) -> status.
 * Forward the connection offset and ID, saving the application error across the call. */
LOCAL_FUNCTION quic_on_stop_sending
    ENTER   0, 0, 1
    mov     x19, x0
    mov     x20, x2
    ldr     x21, [x1, #16]
    bl      quic_peer_stream
    ldr     x9, [x20, #8]
    cbz     x9, 99f
    add     x10, x19, x9
    ldr     x9, [x10, #S_FLAGS]
    tst     x9, #SF_RESET
    b.ne    99f
    str     x21, [x10, #S_RESET_CODE]
    str     x21, [x10, #S_APP_CODE]
    mov     x11, #(SF_RESET | SF_RESET_SEND)
    orr     x9, x9, x11
    tst     x9, #SF_TOLD_RESET
    b.ne    1f
    orr     x9, x9, #SF_TELL_RESET
1:  str     x9, [x10, #S_FLAGS]
    mov     x0, x19
    add     x1, x20, #8
    bl      quic_stream_drop
99: LEAVE   0, 0, 1
END_FUNCTION quic_on_stop_sending

/* quic_on_max_stream_data(state, request, outcome) -> status.
 * Forward the connection offset and ID, saving the send limit across the call. */
LOCAL_FUNCTION quic_on_max_stream_data
    ENTER   0
    mov     x19, x0
    mov     x20, x2
    ldr     x21, [x1, #16]
    bl      quic_peer_stream
    ldr     x9, [x20, #8]
    cbz     x9, 99f
    add     x10, x19, x9
    ldr     x9, [x10, #S_TX_MAX]
    cmp     x21, x9
    csel    x9, x21, x9, hi
    str     x9, [x10, #S_TX_MAX]
99: LEAVE   0
END_FUNCTION quic_on_max_stream_data
.space 16  /* retain the placement of downstream linked functions */

/* ---------------------------------------------------------------- What the application hears */

/*
 * quic_stream_tell(stream) -> 1 when the stream is over and freed; else 0
 * after STREAM_OPENED, STREAM_DATA of the bytes in order, STREAM_FIN,
 * STREAM_RESET and STREAM_ACKED go out while the action room allows; new
 * credit is given.
 * x19 the connection. x20 stream, x21 the next segment.
 */
LOCAL_FUNCTION quic_stream_tell
    ENTER   COPY_LOCALS + HEAP_FREE_LOCALS + 32
    mov     x20, x0
    ldr     x9, [x20, #S_FLAGS]
    tst     x9, #SF_TELL_OPEN
    b.eq    1f
    ldr     x9, [x20, #S_ID]
    cmn     x9, #1
    b.ne    11f
    ldr     x9, [x20, #S_FLAGS]
    tst     x9, #SF_LOCAL
    b.eq    1f
11: ldr     x0, [x28, #SC_ACTIONS]
    add     x1, x28, #SC_RESERVE
    add     x2, x28, #SC_ROOM
    bl      quic_room
    ldr     x0, [x28, #SC_ROOM]
    cmp     x0, #QUIC_ACT_OPENED_SIZE
    b.lo    8f
    mov     x0, #QUIC_ACTION_STREAM_OPENED
    mov     x1, #QUIC_ACT_OPENED_SIZE
    APPEND_ACTION (96 + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mov     x21, x0
    mov     x0, x27
    mov     x1, x20
    add     x2, x21, #QUIC_ACT_STREAM
    bl      quic_stream_handle
    mov     x0, x27
    mov     x1, x19
    add     x2, x21, #QUIC_ACT_S_CONN
    bl      quic_conn_handle
    ldr     x9, [x20, #S_TAG]
    str     x9, [x21, #QUIC_ACT_S_TAG]
    ldr     x9, [x20, #S_FLAGS]
    bic     x9, x9, #SF_TELL_OPEN
    str     x9, [x20, #S_FLAGS]
1:  ldr     x9, [x20, #S_FLAGS]             /* data in order */
    tst     x9, #SF_TELL_OPEN
    b.ne    8f
2:  ldr     x21, [x20, #S_RX_HEAD]
    cbz     x21, 4f
    add     x22, x27, x21
    ldr     x9, [x22, #R_OFFSET]
    ldr     x10, [x20, #S_RX_DONE]
    cmp     x9, x10
    b.ne    4f
    ldr     x0, [x28, #SC_ACTIONS]
    add     x1, x28, #SC_RESERVE
    add     x2, x28, #SC_ROOM
    bl      quic_room
    ldr     x0, [x28, #SC_ROOM]
    subs    x23, x0, #(QUIC_ACT_S_DATA + 8)
    b.ls    8f
    ldr     x24, [x22, #R_LEN]
    cmp     x24, x23
    csel    x24, x24, x23, ls               /* the bytes that fit */
    add     x1, x24, #(QUIC_ACT_S_DATA + 7)
    and     x1, x1, #~7
    mov     x0, #QUIC_ACTION_STREAM_DATA
    APPEND_ACTION (96 + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mov     x25, x0
    mov     x0, x27
    mov     x1, x20
    add     x2, x25, #QUIC_ACT_STREAM
    bl      quic_stream_handle
    str     x24, [x25, #QUIC_ACT_S_COUNT]
    add     x0, x25, #QUIC_ACT_S_DATA
    add     x1, x22, #R_DATA
    mov     x2, x24
    COPY_BYTES 0
    ldr     x9, [x20, #S_RX_DONE]
    add     x9, x9, x24
    str     x9, [x20, #S_RX_DONE]
    ldr     x9, [x19, #C_RX_DONE]
    add     x9, x9, x24
    str     x9, [x19, #C_RX_DONE]
    ldr     x10, [x22, #R_LEN]
    cmp     x24, x10
    b.lo    3f
    ldr     x9, [x22, #R_NEXT]              /* the whole segment went */
    str     x9, [x20, #S_RX_HEAD]
    mov     x0, x21
    HEAP_FREE COPY_LOCALS
    b       2b
3:  sub     x10, x10, x24                   /* part of it: move the rest down */
    str     x10, [x22, #R_LEN]
    ldr     x9, [x22, #R_OFFSET]
    add     x9, x9, x24
    str     x9, [x22, #R_OFFSET]
    add     x0, x22, #R_DATA
    add     x1, x0, x24
    mov     x2, x10
    MOVE_BYTES_FORWARD
    b       8f
4:  ldr     x9, [x20, #S_FLAGS]             /* FIN */
    tst     x9, #(SF_TOLD_FIN | SF_TOLD_RESET)
    b.ne    5f
    ldr     x10, [x20, #S_RX_FINAL]
    ldr     x11, [x20, #S_RX_DONE]
    cmp     x10, x11
    b.ne    5f
    ldr     x0, [x28, #SC_ACTIONS]
    add     x1, x28, #SC_RESERVE
    add     x2, x28, #SC_ROOM
    bl      quic_room
    ldr     x0, [x28, #SC_ROOM]
    cmp     x0, #QUIC_ACT_FIN_SIZE
    b.lo    8f
    mov     x0, #QUIC_ACTION_STREAM_FIN
    mov     x1, #QUIC_ACT_FIN_SIZE
    APPEND_ACTION (96 + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mov     x21, x0
    mov     x0, x27
    mov     x1, x20
    add     x2, x21, #QUIC_ACT_STREAM
    bl      quic_stream_handle
    ldr     x9, [x20, #S_FLAGS]
    mov     x10, #(SF_TOLD_FIN | SF_RX_DONE)
    orr     x9, x9, x10
    str     x9, [x20, #S_FLAGS]
5:  ldr     x9, [x20, #S_FLAGS]             /* RESET */
    tst     x9, #SF_TELL_RESET
    b.eq    6f
    ldr     x0, [x28, #SC_ACTIONS]
    add     x1, x28, #SC_RESERVE
    add     x2, x28, #SC_ROOM
    bl      quic_room
    ldr     x0, [x28, #SC_ROOM]
    cmp     x0, #QUIC_ACT_RESET_SIZE
    b.lo    8f
    mov     x0, #QUIC_ACTION_STREAM_RESET
    mov     x1, #QUIC_ACT_RESET_SIZE
    APPEND_ACTION (96 + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mov     x21, x0
    mov     x0, x27
    mov     x1, x20
    add     x2, x21, #QUIC_ACT_STREAM
    bl      quic_stream_handle
    ldr     x9, [x20, #S_RESET_CODE]
    str     x9, [x21, #QUIC_ACT_S_CODE]
    ldr     x9, [x20, #S_FLAGS]
    bic     x9, x9, #SF_TELL_RESET
    orr     x9, x9, #SF_TOLD_RESET
    str     x9, [x20, #S_FLAGS]
6:  ldr     x9, [x20, #S_ACKED]             /* bytes the peer acknowledged */
    ldr     x10, [x20, #S_ACK_TOLD]
    cmp     x9, x10
    b.eq    61f
    ldr     x0, [x28, #SC_ACTIONS]
    add     x1, x28, #SC_RESERVE
    add     x2, x28, #SC_ROOM
    bl      quic_room
    ldr     x0, [x28, #SC_ROOM]
    cmp     x0, #QUIC_ACT_ACKED_SIZE
    b.lo    8f
    mov     x0, #QUIC_ACTION_STREAM_ACKED
    mov     x1, #QUIC_ACT_ACKED_SIZE
    APPEND_ACTION (96 + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mov     x21, x0
    mov     x0, x27
    mov     x1, x20
    add     x2, x21, #QUIC_ACT_STREAM
    bl      quic_stream_handle
    ldr     x9, [x20, #S_ACKED]
    ldr     x10, [x20, #S_ACK_TOLD]
    sub     x10, x9, x10
    str     x10, [x21, #QUIC_ACT_S_COUNT]
    str     x9, [x20, #S_ACK_TOLD]
61: add     x0, x27, #ST_CONFIG
    mov     x1, x19
    mov     x2, x20
    bl      quic_stream_credit
    ldr     x9, [x20, #S_FLAGS]             /* over both ways? */
    tbz     x9, #6, 8f                      /* SF_FIN_ACKED */
    tbz     x9, #8, 8f                      /* SF_RX_DONE */
    tst     x9, #(SF_TOLD_FIN | SF_TOLD_RESET)
    b.eq    8f
    mov     x10, #(SF_TELL_RESET | SF_RESET_SEND | SF_STOP_SEND)
    tst     x9, x10
    b.ne    8f
    tbnz    x9, #0, 7f                      /* SF_LOCAL */
    ldr     x9, [x19, #C_PEER_DONE]         /* a stream of the peer is over: room for one more */
    add     x9, x9, #1
    str     x9, [x19, #C_PEER_DONE]
    ldr     x10, [x27, #(ST_CONFIG + QUIC_CFG_MAX_STREAMS)]
    add     x10, x10, x9
    ldr     x11, [x19, #C_PEER_MAX]
    cmp     x10, x11
    b.ls    7f
    str     x10, [x19, #C_PEER_MAX]
    ldr     x9, [x19, #C_FLAGS]
    orr     x9, x9, #CF_MAX_STREAMS
    str     x9, [x19, #C_FLAGS]
7:  sub     x9, x20, x27
    str     x9, [sp, #96]
    add     x1, sp, #96
    mov     x0, x27
    bl      quic_stream_free
    mov     x0, #1
    b       9f
8:  mov     x0, #0
9:  LEAVE   COPY_LOCALS + HEAP_FREE_LOCALS + 32
END_FUNCTION quic_stream_tell

/*
 * quic_stream_credit(config, connection, stream) -> status.
 * Update the receive limits (RFC 9000 §§4.1–4.2).
 */
LOCAL_FUNCTION quic_stream_credit
    UNWIND_END_PROLOGUE
    mov     x15, #((1 << 62) - 1)
    ldr     x9, [x2, #S_FLAGS]
    tst     x9, #SF_RX_DONE
    b.ne    1f
    ldr     x10, [x2, #S_RX_FINAL]
    cmn     x10, #1
    b.ne    1f
    ldr     x10, [x0, #QUIC_CFG_STREAM_DATA]
    ldr     x11, [x2, #S_RX_DONE]
    ldr     x12, [x2, #S_RX_MAX]
    sub     x13, x12, x11
    cmp     x13, x10, lsr #1
    b.hi    1f
    add     x11, x11, x10
    cmp     x11, x15
    csel    x11, x11, x15, ls
    cmp     x11, x12
    b.ls    1f
    str     x11, [x2, #S_RX_MAX]
    orr     x9, x9, #SF_MSD
    str     x9, [x2, #S_FLAGS]
1:  ldr     x10, [x0, #QUIC_CFG_MAX_DATA]
    ldr     x11, [x1, #C_RX_DONE]
    ldr     x12, [x1, #C_RX_MAX]
    sub     x13, x12, x11
    cmp     x13, x10, lsr #1
    b.hi    9f
    add     x11, x11, x10
    cmp     x11, x15
    csel    x11, x11, x15, ls
    cmp     x11, x12
    b.ls    9f
    str     x11, [x1, #C_RX_MAX]
    ldr     x9, [x1, #C_FLAGS]
    orr     x9, x9, #CF_MAX_DATA
    str     x9, [x1, #C_FLAGS]
9:  mov     x0, #QUIC_OK
    ret
END_FUNCTION quic_stream_credit

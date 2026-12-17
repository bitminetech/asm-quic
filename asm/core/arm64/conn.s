/*
 * Connections: slots, connection IDs, the start of each role, closing and
 * draining (RFC 9000 section 10), and dropping the keys of a space (RFC 9001
 * section 4.9).
 */

.set INITIAL_RTT, 333000                /* RFC 9002 section 6.2.2, microseconds */
.set MAX_DATAGRAM, 1200                 /* the datagrams we send */
.set INITIAL_WINDOW, 12000              /* 10 datagrams (RFC 9002 section 7.2) */
.set MINIMUM_WINDOW, 2400               /* 2 datagrams */

/*
 * quic_conn_new(state, role, offset): start a connection, its sent ring and
 * its TLS block. Return status QUIC_OK and write the state-relative slot
 * offset, or write zero when no slot or heap block is available.
 */
LOCAL_FUNCTION quic_conn_new
    ENTER   ZERO_LOCALS + HEAP_ALLOC_LOCALS
    mov     x27, x0
    ldr     x20, [x1]
    mov     x21, x2
    ldr     x9, [x27, #ST_CONN_OFF]
    add     x19, x27, x9
    mov     x0, x19
    add     x1, x27, #ST_CONN_COUNT
    mov     x9, #C_SIZE
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      quic_alloc_slot
    cbz     x0, 10f
    mov     x0, #0
    b       9f
10: ldr     x9, [sp, #104]
    add     x19, x19, x9
    mov     x9, #CS_HANDSHAKE
    str     x9, [x19, #C_STATE]
    str     x20, [x19, #C_ROLE]
    mov     x9, #NONE
    str     x9, [x19, #C_NCID_SEQ]
    str     x9, [x19, #C_RETIRE_SEQ]
    str     x9, [x19, #(C_RSCID + QUIC_CID_LENGTH)]
    str     x9, [x19, #C_PHASE_PN]
    str     x9, [x19, #C_PREV_UNTIL]
    str     x9, [x19, #C_STREAM_HEAD]
    str     x9, [x19, #C_RTT_FIRST]
    str     x9, [x19, #C_LOSS_AT]
    str     x9, [x19, #C_IDLE_AT]
    str     x9, [x19, #C_CLOSE_AT]
    str     x9, [x19, #C_PING_AT]
    str     x9, [x19, #C_SSTHRESH]
    add     x10, x19, #C_SPACES
    mov     x11, #3
1:  str     x9, [x10, #SP_LARGEST_ACKED]
    str     x9, [x10, #SP_LARGEST_RECV]
    str     x9, [x10, #SP_ACK_AT]
    str     x9, [x10, #SP_LOSS_TIME]
    str     x9, [x10, #SP_LAST_ELICIT]
    add     x10, x10, #SP_SIZE
    subs    x11, x11, #1
    b.ne    1b
    MOV64   x9, INITIAL_WINDOW
    str     x9, [x19, #C_CWND]
    MOV64   x9, INITIAL_RTT
    str     x9, [x19, #C_RTT_SMOOTH]
    lsr     x9, x9, #1
    str     x9, [x19, #C_RTT_VAR]
    mov     x9, #25000
    str     x9, [x19, #C_P_ACK_DELAY]
    mov     x9, #3
    str     x9, [x19, #C_P_ACK_EXP]
    ldr     x9, [x27, #ST_NOW]
    str     x9, [x19, #C_START]
    ldr     x9, [x27, #(ST_CONFIG + QUIC_CFG_MAX_DATA)]
    str     x9, [x19, #C_RX_MAX]
    ldr     x9, [x27, #(ST_CONFIG + QUIC_CFG_MAX_STREAMS)]
    str     x9, [x19, #C_PEER_MAX]
    ldr     x9, [x27, #(ST_CONFIG + QUIC_CFG_IDLE)]
    mov     x10, #1000
    mul     x9, x9, x10
    str     x9, [x19, #C_IDLE_US]
    /* Our connection ID. */
    sub     x9, x19, x27
    str     x9, [sp, #96]
    add     x0, x27, #ST_CONN_OFF
    add     x1, sp, #96
    add     x2, sp, #104
    bl      quic_conn_index
    ldr     x0, [sp, #104]
    strh    w0, [x19, #C_LCID]
    ldr     w9, [x19, #C_GEN]
    strh    w9, [x19, #(C_LCID + 2)]
    add     x0, x19, #(C_LCID + 4)
    mov     x1, #4
    bl      quic_random
    /* The ring of sent packets. */
    ldr     x9, [x27, #(ST_CONFIG + QUIC_CFG_SENT)]
    mov     x10, #SR_SIZE
    mul     x0, x9, x10
    HEAP_ALLOC ZERO_LOCALS
    cbz     x0, 8f
    str     x0, [x19, #C_SENT]
    add     x0, x27, x0
    sub     x0, x0, #(HB_HEADER - HB_ORDER)
    add     x1, x19, #C_SENT_CAP
    bl      quic_heap_room
    ldr     x0, [x19, #C_SENT_CAP]
    lsr     x0, x0, #7                      /* SR_SIZE is 128 */
    str     x0, [x19, #C_SENT_CAP]
    /* Initialize the history descriptor in the sent ring's spare tail. */
    ldr     x9, [x19, #C_SENT]
    add     x9, x27, x9
    add     x9, x9, x0, lsl #7
    stp     xzr, xzr, [x9, #QPH_OFFSET]
    str     xzr, [x9, #QPH_COUNT]
    /* The TLS block. */
    MOV64   x0, T_SIZE
    HEAP_ALLOC ZERO_LOCALS
    cbz     x0, 8f
    str     x0, [x19, #C_TLS]
    add     x20, x27, x0
    mov     x0, x20
    mov     x1, #T_LIST
    ZERO_BYTES 0
    MOV64   x9, (QUIC_BL_FIXED + TRANSCRIPT_ROOM)
    str     x9, [x20, #(T_LIST + QUIC_BL_SIZE)]
    mov     x9, #QUIC_BL_FIXED
    str     x9, [x20, #(T_LIST + QUIC_BL_OFFSET)]
    str     xzr, [x20, #(T_LIST + QUIC_BL_COUNT)]
    sub     x0, x19, x27
    b       9f
8:  mov     x0, x27
    add     x1, sp, #96
    bl      quic_conn_free
    mov     x0, #0
9:  str     x0, [x21]
    mov     x0, #QUIC_OK
    LEAVE   ZERO_LOCALS + HEAP_ALLOC_LOCALS
END_FUNCTION quic_conn_new

/*
 * quic_conn_free(state, offset): release the connection's heap blocks and
 * streams, then mark its slot free. The input word is state-relative.
 */
LOCAL_FUNCTION quic_conn_free
    ENTER   STREAM_PTR_LOCALS + HEAP_FREE_LOCALS
    mov     x27, x0
    ldr     x19, [x1]
    add     x19, x27, x19
    ldr     x0, [x19, #C_TLS]
    HEAP_FREE STREAM_PTR_LOCALS
    ldr     x22, [x19, #C_SENT]
    cbz     x22, 4f
    ldr     x9, [x19, #C_SENT_CAP]
    add     x10, x27, x22
    add     x10, x10, x9, lsl #7          /* SR_SIZE is 128 */
    ldr     x0, [x10, #QPH_OFFSET]
    cbz     x0, 5f
    HEAP_FREE STREAM_PTR_LOCALS
5:  mov     x0, x22
    HEAP_FREE STREAM_PTR_LOCALS
4:  ldr     x0, [x19, #C_TOKEN]
    HEAP_FREE STREAM_PTR_LOCALS
    add     x20, x19, #C_SPACES
    mov     x21, #3
1:  ldr     x0, [x20, #SP_CTX]
    HEAP_FREE STREAM_PTR_LOCALS
    ldr     x0, [x20, #SP_CRX]
    HEAP_FREE STREAM_PTR_LOCALS
    str     xzr, [x20, #SP_CTX]
    str     xzr, [x20, #SP_CRX]
    add     x20, x20, #SP_SIZE
    subs    x21, x21, #1
    b.ne    1b
    ldr     x20, [x19, #C_STREAM_HEAD]       /* every stream of the connection */
2:  cmn     x20, #1
    b.eq    3f
    STREAM_PTR 0, 0, x20
    ldr     x20, [x0, #S_NEXT]             /* save the successor before unlink */
    add     x1, sp, #104
    mov     x0, x27
    bl      quic_stream_free
    b       2b
3:  str     xzr, [x19, #C_TLS]
    str     xzr, [x19, #C_SENT]
    str     xzr, [x19, #C_TOKEN]
    str     wzr, [x19, #C_USED]
    mov     x0, #QUIC_OK
    LEAVE   STREAM_PTR_LOCALS + HEAP_FREE_LOCALS
END_FUNCTION quic_conn_free

/* quic_space(space, offset): produce the connection-relative byte offset. */
LOCAL_FUNCTION quic_space
    UNWIND_END_PROLOGUE
    ldr     x0, [x0]
    mov     x2, #SP_SIZE
    mul     x0, x0, x2
    add     x0, x0, #C_SPACES
    str     x0, [x1]
    mov     x0, #0
    ret
END_FUNCTION quic_space

/*
 * quic_conn_find(dcid, n, node, offset) -> status.
 * dcid is an aligned eight-byte input, read only when *n is eight.
 * The result is the node-relative slot offset, or zero on a miss.
 */
LOCAL_FUNCTION quic_conn_find
    UNWIND_END_PROLOGUE
    ldr     x4, [x1]
    cmp     x4, #8
    b.ne    8f
    ldr     x4, [x0]
    and     x5, x4, #0xffff
    ldr     x6, [x2, #ST_CONN_COUNT]
    cmp     x5, x6
    b.hs    8f
    ldr     x6, [x2, #ST_CONN_OFF]
    mov     x7, #C_SIZE
    madd    x5, x5, x7, x6
    add     x6, x2, x5
    ldr     w7, [x6, #C_USED]
    cbz     w7, 8f
    ldr     x7, [x6, #C_LCID]
    cmp     x7, x4
    b.ne    8f
    ldr     x7, [x6, #C_STATE]
    cmp     x7, #CS_DONE
    b.eq    8f
    b       9f
8:  mov     x5, #0
9:  str     x5, [x3]
    mov     x0, #0
    ret
END_FUNCTION quic_conn_find

/* Lookup by original destination ID, socket and address. Output is a
 * node-relative slot offset or zero. All arguments are buffer pointers. */
LOCAL_FUNCTION quic_conn_find_odcid
    UNWIND_END_PROLOGUE
    ldr     x9, [x4]
    cmp     x9, #QUIC_CID_SIZE
    b.lo    7f
    ldr     x10, [x0, #QUIC_CID_LENGTH]
    cmp     x10, #QUIC_CID_MAX
    b.hi    8f
    ldr     x11, [x3, #ST_CONN_COUNT]
    ldr     x12, [x3, #ST_CONN_OFF]
    add     x12, x3, x12
    ldr     x1, [x1]
1:  cbz     x11, 8f
    ldr     w9, [x12, #C_USED]
    cbz     w9, 2f
    ldr     x9, [x12, #C_ROLE]
    cbz     x9, 2f
    ldr     x9, [x12, #C_STATE]
    cmp     x9, #CS_HANDSHAKE
    b.ne    2f
    ldr     x9, [x12, #C_SOCKET]
    cmp     x9, x1
    b.ne    2f
    ldr     x9, [x12, #(C_ODCID + QUIC_CID_LENGTH)]
    cmp     x9, x10
    b.ne    2f
    ldr     x9, [x0, #QUIC_CID_ID]
    ldr     x13, [x12, #(C_ODCID + QUIC_CID_ID)]
    cmp     x9, x13
    b.ne    2f
    ldr     x9, [x0, #(QUIC_CID_ID + 8)]
    ldr     x13, [x12, #(C_ODCID + QUIC_CID_ID + 8)]
    cmp     x9, x13
    b.ne    2f
    ldr     x9, [x0, #(QUIC_CID_ID + 16)]
    ldr     x13, [x12, #(C_ODCID + QUIC_CID_ID + 16)]
    cmp     x9, x13
    b.ne    2f
    ldr     x9, [x2, #0]
    ldr     x13, [x12, #C_ADDR]
    cmp     x9, x13
    b.ne    2f
    ldr     x9, [x2, #8]
    ldr     x13, [x12, #(C_ADDR + 8)]
    cmp     x9, x13
    b.ne    2f
    ldr     x9, [x2, #16]
    ldr     x13, [x12, #(C_ADDR + 16)]
    cmp     x9, x13
    b.ne    2f
    ldr     x9, [x2, #24]
    ldr     x13, [x12, #(C_ADDR + 24)]
    cmp     x9, x13
    b.ne    2f
    sub     x12, x12, x3
    b       9f
2:  add     x12, x12, #C_SIZE
    sub     x11, x11, #1
    b       1b
7:  mov     x0, #1
    ret
8:  mov     x12, #0
9:  str     x12, [x5]
    mov     x0, #0
    ret
END_FUNCTION quic_conn_find_odcid

/* RFC 9002 §6.2.1. Arguments: connection slot, space word, period output word. */
LOCAL_FUNCTION quic_pto_period
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    cmp     x1, #SPACE_APP
    b.hi    9f
    ldr     x3, [x0, #C_RTT_VAR]
    lsr     x4, x3, #62
    cbnz    x4, 9f
    lsl     x3, x3, #2
    mov     x4, #1000
    cmp     x3, x4
    csel    x3, x3, x4, hs
    ldr     x4, [x0, #C_RTT_SMOOTH]
    adds    x3, x3, x4
    b.cs    9f
    cmp     x1, #SPACE_APP
    b.ne    1f
    ldr     x4, [x0, #C_P_ACK_DELAY]
    adds    x3, x3, x4
    b.cs    9f
1:  ldr     x4, [x0, #C_PTO_COUNT]
    mov     x5, #64
    cmp     x4, x5
    b.hs    9f
    lsl     x5, x3, x4
    lsr     x6, x5, x4
    cmp     x6, x3
    b.ne    9f
    str     x5, [x2]
    mov     x0, #QUIC_OK
    ret
9:  mov     x0, #QUIC_INVALID_ARGUMENT
    ret
END_FUNCTION quic_pto_period

/*
 * quic_conn_close(conn, now, error, reason) -> status: queue a local
 * CONNECTION_CLOSE and stay closing for three probe timeouts.
 */
LOCAL_FUNCTION quic_conn_close
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #C_STATE]
    cmp     x9, #CS_CLOSING
    b.hs    9f
    ldr     x9, [x2]
    str     x9, [x0, #C_ERROR]
    ldr     x9, [x0, #C_REASON]
    cbnz    x9, 1f
    ldr     x9, [x3]
    str     x9, [x0, #C_REASON]
1:  mov     x9, #CS_CLOSING
    str     x9, [x0, #C_STATE]
    ldr     x9, [x0, #C_FLAGS]
    orr     x9, x9, #CF_CLOSE_FRAME
    orr     x9, x9, #CF_GONE
    str     x9, [x0, #C_FLAGS]
    b       quic_close_timer
9:  mov     x0, #QUIC_OK
    ret
END_FUNCTION quic_conn_close

/* Preserve the verified drain and close-timer layout. */
.space 52

/*
 * quic_conn_drain(conn, now, error) -> status: the peer closed, or a stateless reset came: the
 * connection drains for three probe timeouts and sends nothing (RFC 9000
 * section 10.2.2).
 */
LOCAL_FUNCTION quic_conn_drain
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #C_STATE]
    cmp     x9, #CS_DRAINING
    b.hs    9f
    cmp     x9, #CS_CLOSING
    b.eq    1f
    ldr     x9, [x2]
    str     x9, [x0, #C_ERROR]
1:  mov     x9, #CS_DRAINING
    str     x9, [x0, #C_STATE]
    ldr     x9, [x0, #C_FLAGS]
    orr     x9, x9, #CF_GONE
    bic     x9, x9, #CF_CLOSE_FRAME
    str     x9, [x0, #C_FLAGS]
    b       quic_close_timer
9:  mov     x0, #QUIC_OK
    ret
END_FUNCTION quic_conn_drain

/* Keep the checked timer's PC-relative call to quic_pto_period unchanged. */
.space 64

/* Install a three-PTO deadline from an explicit clock snapshot. */
LOCAL_FUNCTION quic_close_timer
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    mov     x9, #SPACE_APP
    str     x9, [sp, #32]
    str     xzr, [x0, #C_PTO_COUNT]
    add     x1, sp, #32
    add     x2, sp, #40
    bl      quic_pto_period
    cbnz    x0, 1f
    ldr     x10, [sp, #40]
    ldr     x1, [sp, #24]
    ldr     x9, [x1]
    adds    x9, x9, x10
    b.cs    1f
    adds    x9, x9, x10
    b.cs    1f
    adds    x9, x9, x10
    b.cs    1f
    cmn     x9, #1
    b.ne    2f
1:  mov     x9, #(NONE - 1)
2:  ldr     x1, [sp, #16]
    str     x9, [x1, #C_CLOSE_AT]
    mov     x9, #NONE
    str     x9, [x1, #C_LOSS_AT]
    str     x9, [x1, #C_PING_AT]
    mov     x0, #QUIC_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_close_timer

/*
 * quic_discard_space(state, request) -> status. The QDS request is also
 * the input to quic_drop_space_records. The stack word for the space offset
 * is dead before the two heap releases. Both return paths forward status zero.
 */
LOCAL_FUNCTION quic_discard_space
    ENTER   HEAP_FREE_LOCALS
    mov     x27, x0
    ldr     x19, [x1, #QDS_CONN]
    add     x19, x27, x19
    mov     x20, x1
    add     x0, x20, #QDS_SPACE
    add     x1, sp, #96
    bl      quic_space
    ldr     x21, [sp, #96]
    add     x21, x19, x21
    ldr     x9, [x21, #SP_FLAGS]
    tst     x9, #SPF_DISCARDED
    b.ne    9f
    mov     x9, #SPF_DISCARDED
    str     x9, [x21, #SP_FLAGS]
    mov     x0, x27
    mov     x1, x20
    bl      quic_drop_space_records
    ldr     x0, [x21, #SP_CTX]
    HEAP_FREE 0
    ldr     x0, [x21, #SP_CRX]
    HEAP_FREE 0
    str     xzr, [x21, #SP_CTX]
    str     xzr, [x21, #SP_CRX]
    str     xzr, [x21, #SP_CTX_LEN]
    str     xzr, [x21, #SP_CTX_SENT]
    str     xzr, [x21, #SP_ACK_COUNT]
    mov     x9, #NONE
    str     x9, [x21, #SP_ACK_AT]
    str     x9, [x21, #SP_LOSS_TIME]
    str     x9, [x21, #SP_LAST_ELICIT]
    str     xzr, [x19, #C_PTO_COUNT]
    mov     x0, x19
    add     x1, x27, #ST_NOW
    bl      quic_set_loss_timer
9:  LEAVE   HEAP_FREE_LOCALS
END_FUNCTION quic_discard_space

/*
 * quic_confirm(state, connection) -> status. Confirm a client handshake,
 * discard the Handshake space and release the TLS block.
 */
LOCAL_FUNCTION quic_confirm
    ENTER   HEAP_FREE_LOCALS
    mov     x27, x0
    ldr     x19, [x1]
    add     x19, x27, x19
    ldr     x9, [x19, #C_FLAGS]
    orr     x9, x9, #CF_CONFIRMED
    str     x9, [x19, #C_FLAGS]
    sub     x9, x19, x0
    mov     x10, #SPACE_HANDSHAKE
    stp     x9, x10, [sp, #96]
    add     x1, sp, #96
    bl      quic_discard_space
    ldr     x0, [x19, #C_TLS]
    HEAP_FREE 0
    str     xzr, [x19, #C_TLS]
    mov     x0, #QUIC_OK
    LEAVE   HEAP_FREE_LOCALS
END_FUNCTION quic_confirm

/*
 * Restart from the explicit connection, clock word and keep-alive word.
 * UINT64_MAX / 1000 bounds the millisecond values before conversion.
 */
LOCAL_FUNCTION quic_idle_reset
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    ldr     x9, [x0, #C_IDLE_US]
    ldr     x10, [x0, #C_P_IDLE]
    MOV64   x11, 0x4189374bc6a7ef
    cmp     x10, x11
    b.hi    1f
    mov     x11, #1000
    mul     x10, x10, x11
    b       2f
1:  mov     x10, #NONE
2:  cbz     x9, 3f
    cmp     x10, #0
    csel    x10, x9, x10, eq
    cmp     x10, x9
    csel    x10, x9, x10, hi
3:  cbz     x10, 5f
    mov     x9, #SPACE_APP
    stp     x10, x9, [sp, #40]
    add     x1, sp, #48
    add     x2, sp, #56
    bl      quic_pto_period
    cbnz    x0, 4f
    ldr     x9, [sp, #56]
    ldr     x10, [sp, #40]
    adds    x11, x9, x9
    b.cs    4f
    adds    x9, x11, x9
    b.cs    4f
    cmp     x9, x10
    csel    x9, x10, x9, lo
    ldr     x1, [sp, #24]
    ldr     x11, [x1]
    adds    x9, x9, x11
    b.cs    4f
    cmn     x9, #1
    b.ne    6f
4:  mov     x9, #(NONE - 1)
    b       6f
5:  mov     x9, #NONE
6:  ldr     x0, [sp, #16]
    str     x9, [x0, #C_IDLE_AT]
    ldr     x2, [sp, #32]
    ldr     x9, [x2]
    cbz     x9, 8f
    MOV64   x11, 0x4189374bc6a7ef
    cmp     x9, x11
    b.hi    7f
    mov     x11, #1000
    mul     x9, x9, x11
    ldr     x1, [sp, #24]
    ldr     x11, [x1]
    adds    x9, x9, x11
    b.cs    7f
    cmn     x9, #1
    b.ne    9f
7:  mov     x9, #(NONE - 1)
    b       9f
8:  mov     x9, #NONE
9:  str     x9, [x0, #C_PING_AT]
    mov     x0, #QUIC_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_idle_reset

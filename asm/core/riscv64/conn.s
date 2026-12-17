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
    mv      s9, a0
    ld      s2, 0(a1)
    mv      s3, a2
    ld      t0, ST_CONN_OFF(s9)
    add     s1, s9, t0
    mv      a0, s1
    addi    a1, s9, ST_CONN_COUNT
    li      t0, C_SIZE
    sd      t0, FL(sp)
    addi    a2, sp, FL
    addi    a3, sp, FL + 8
    call    quic_alloc_slot
    beqz    a0, 10f
    li      a0, 0
    j       9f
10: ld      t0, FL + 8(sp)
    add     s1, s1, t0
    li      t0, CS_HANDSHAKE
    sd      t0, C_STATE(s1)
    sd      s2, C_ROLE(s1)
    li      t0, NONE
    sd      t0, C_NCID_SEQ(s1)
    sd      t0, C_RETIRE_SEQ(s1)
    sd      t0, (C_RSCID + QUIC_CID_LENGTH)(s1)
    SDX     t0, s1, C_PHASE_PN
    SDX     t0, s1, C_PREV_UNTIL
    SDX     t0, s1, C_STREAM_HEAD
    SDX     t0, s1, C_RTT_FIRST
    SDX     t0, s1, C_LOSS_AT
    SDX     t0, s1, C_IDLE_AT
    SDX     t0, s1, C_CLOSE_AT
    SDX     t0, s1, C_PING_AT
    SDX     t0, s1, C_SSTHRESH
    addi    t1, s1, C_SPACES
    li      t2, 3
1:  sd      t0, SP_LARGEST_ACKED(t1)
    sd      t0, SP_LARGEST_RECV(t1)
    sd      t0, SP_ACK_AT(t1)
    sd      t0, SP_LOSS_TIME(t1)
    sd      t0, SP_LAST_ELICIT(t1)
    addi    t1, t1, SP_SIZE
    addi    t2, t2, -1
    bnez    t2, 1b
    li      t0, INITIAL_WINDOW
    SDX     t0, s1, C_CWND
    li      t0, INITIAL_RTT
    SDX     t0, s1, C_RTT_SMOOTH
    srli    t0, t0, 1
    SDX     t0, s1, C_RTT_VAR
    li      t0, 25000
    SDX     t0, s1, C_P_ACK_DELAY
    li      t0, 3
    SDX     t0, s1, C_P_ACK_EXP
    ld      t0, ST_NOW(s9)
    SDX     t0, s1, C_START
    CFG     t0, QUIC_CFG_MAX_DATA
    SDX     t0, s1, C_RX_MAX
    CFG     t0, QUIC_CFG_MAX_STREAMS
    SDX     t0, s1, C_PEER_MAX
    CFG     t0, QUIC_CFG_IDLE
    li      t1, 1000
    mul     t0, t0, t1
    SDX     t0, s1, C_IDLE_US
    /* Our connection ID. */
    sub     t0, s1, s9
    sd      t0, FL(sp)
    addi    a0, s9, ST_CONN_OFF
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_conn_index
    ld      a0, (FL + 8)(sp)
    sh      a0, C_LCID(s1)
    lwu     t0, C_GEN(s1)
    sh      t0, (C_LCID + 2)(s1)
    addi    a0, s1, (C_LCID + 4)
    li      a1, 4
    call    quic_random
    /* The ring of sent packets. */
    CFG     t0, QUIC_CFG_SENT
    li      t1, SR_SIZE
    mul     a0, t0, t1
    HEAP_ALLOC ZERO_LOCALS
    beqz    a0, 8f
    SDX     a0, s1, C_SENT
    add     a0, s9, a0
    addi    a0, a0, (HB_ORDER - HB_HEADER)
    ADDX    a1, s1, C_SENT_CAP
    call    quic_heap_room
    LDX     a0, s1, C_SENT_CAP
    srli    a0, a0, 7                       # SR_SIZE is 128
    SDX     a0, s1, C_SENT_CAP
    /* Initialize the history descriptor in the sent ring's spare tail. */
    LDX     t0, s1, C_SENT
    add     t0, s9, t0
    slli    a0, a0, 7
    add     t0, t0, a0
    sd      zero, QPH_OFFSET(t0)
    sd      zero, QPH_CAP(t0)
    sd      zero, QPH_COUNT(t0)
    /* The TLS block. */
    li      a0, T_SIZE
    HEAP_ALLOC ZERO_LOCALS
    beqz    a0, 8f
    SDX     a0, s1, C_TLS
    add     s2, s9, a0
    mv      a0, s2
    li      a1, T_LIST
    ZERO_BYTES 0
    li      t0, (QUIC_BL_FIXED + TRANSCRIPT_ROOM)
    sd      t0, (T_LIST + QUIC_BL_SIZE)(s2)
    li      t0, QUIC_BL_FIXED
    sd      t0, (T_LIST + QUIC_BL_OFFSET)(s2)
    sd      zero, (T_LIST + QUIC_BL_COUNT)(s2)
    sub     a0, s1, s9
    j       9f
8:  mv      a0, s9
    addi    a1, sp, FL
    call    quic_conn_free
    li      a0, 0
9:  sd      a0, 0(s3)
    li      a0, QUIC_OK
    LEAVE   ZERO_LOCALS + HEAP_ALLOC_LOCALS
END_FUNCTION quic_conn_new

/*
 * quic_conn_free(state, offset): release the connection's heap blocks and
 * streams, then mark its slot free. The input word is state-relative.
 */
LOCAL_FUNCTION quic_conn_free
    ENTER   STREAM_PTR_LOCALS + HEAP_FREE_LOCALS
    mv      s9, a0
    ld      s1, 0(a1)
    add     s1, s9, s1
    LDX     a0, s1, C_TLS
    HEAP_FREE STREAM_PTR_LOCALS
    LDX     s4, s1, C_SENT
    beqz    s4, 4f
    LDX     t0, s1, C_SENT_CAP
    slli    t0, t0, 7                     # SR_SIZE is 128
    add     t1, s9, s4
    add     t1, t1, t0
    ld      a0, QPH_OFFSET(t1)
    beqz    a0, 5f
    HEAP_FREE STREAM_PTR_LOCALS
5:  mv      a0, s4
    HEAP_FREE STREAM_PTR_LOCALS
4:  ld      a0, C_TOKEN(s1)
    HEAP_FREE STREAM_PTR_LOCALS
    addi    s2, s1, C_SPACES
    li      s3, 3
1:  ld      a0, SP_CTX(s2)
    HEAP_FREE STREAM_PTR_LOCALS
    ld      a0, SP_CRX(s2)
    HEAP_FREE STREAM_PTR_LOCALS
    sd      zero, SP_CTX(s2)
    sd      zero, SP_CRX(s2)
    addi    s2, s2, SP_SIZE
    addi    s3, s3, -1
    bnez    s3, 1b
    LDX     s2, s1, C_STREAM_HEAD           # every stream of the connection
2:  li      t0, -1
    beq     s2, t0, 3f
    STREAM_PTR 0, 0, s2
    ld      s2, S_NEXT(a0)                 # save the successor before unlink
    addi    a1, sp, (FL + 8)
    mv      a0, s9
    call    quic_stream_free
    j       2b
3:  SDX     zero, s1, C_TLS
    SDX     zero, s1, C_SENT
    sd      zero, C_TOKEN(s1)
    sw      zero, C_USED(s1)
    li      a0, QUIC_OK
    LEAVE   STREAM_PTR_LOCALS + HEAP_FREE_LOCALS
END_FUNCTION quic_conn_free

/* quic_space(space, offset): produce the connection-relative byte offset. */
LOCAL_FUNCTION quic_space
    UNWIND_END_PROLOGUE
    ld      a0, 0(a0)
    li      a2, SP_SIZE
    mul     a2, a0, a2
    addi    a2, a2, C_SPACES
    sd      a2, 0(a1)
    li      a0, 0
    ret
END_FUNCTION quic_space

/*
 * quic_conn_find(dcid, n, node, offset) -> status.
 * dcid is an aligned eight-byte input, read only when *n is eight.
 * The result is the node-relative slot offset, or zero on a miss.
 */
LOCAL_FUNCTION quic_conn_find
    UNWIND_END_PROLOGUE
    ld      a4, 0(a1)
    li      a5, 8
    bne     a4, a5, 8f
    lbu     a4, 0(a0)
    lbu     a5, 1(a0)
    slli    a5, a5, 8
    or      a4, a4, a5
    ld      a5, ST_CONN_COUNT(a2)
    bgeu    a4, a5, 8f
    ld      a5, ST_CONN_OFF(a2)
    li      a6, (C_SIZE / 8)
    mul     a6, a4, a6
    slli    a6, a6, 3
    add     a6, a6, a5
    add     a7, a2, a6
    lwu     a5, C_USED(a7)
    beqz    a5, 8f
    /* Packet bytes can start at an unaligned address. */
    lbu     a5, 7(a0)
    .irp byte, 6, 5, 4, 3, 2
    lbu     t0, \byte(a0)
    slli    a5, a5, 8
    or      a5, a5, t0
    .endr
    slli    a5, a5, 16
    or      a5, a5, a4
    ld      t0, C_LCID(a7)
    bne     a5, t0, 8f
    ld      t0, C_STATE(a7)
    li      t1, CS_DONE
    beq     t0, t1, 8f
    j       9f
8:  li      a6, 0
9:  sd      a6, 0(a3)
    li      a0, 0
    ret
END_FUNCTION quic_conn_find

/* Lookup by original destination ID, socket and address. Output is a
 * node-relative slot offset or zero. All arguments are buffer pointers. */
    .option push
    .option norvc
    .p2align 2
LOCAL_FUNCTION quic_conn_find_odcid
    UNWIND_END_PROLOGUE
    ld      t0, 0(a4)
    li      t1, QUIC_CID_SIZE
    bltu    t0, t1, 7f
    ld      a4, QUIC_CID_LENGTH(a0)
    li      t1, QUIC_CID_MAX
    bltu    t1, a4, 8f
    ld      a6, ST_CONN_COUNT(a3)
    ld      a7, ST_CONN_OFF(a3)
    add     a7, a3, a7
    ld      a1, 0(a1)
    li      t2, C_SIZE
1:  beqz    a6, 8f
    lwu     t0, C_USED(a7)
    beqz    t0, 2f
    ld      t0, C_ROLE(a7)
    beqz    t0, 2f
    ld      t0, C_STATE(a7)
    li      t1, CS_HANDSHAKE
    bne     t0, t1, 2f
    ld      t0, C_SOCKET(a7)
    bne     t0, a1, 2f
    ld      t0, (C_ODCID + QUIC_CID_LENGTH)(a7)
    bne     t0, a4, 2f
    ld      t0, QUIC_CID_ID(a0)
    ld      t1, (C_ODCID + QUIC_CID_ID)(a7)
    bne     t0, t1, 2f
    ld      t0, (QUIC_CID_ID + 8)(a0)
    ld      t1, (C_ODCID + QUIC_CID_ID + 8)(a7)
    bne     t0, t1, 2f
    ld      t0, (QUIC_CID_ID + 16)(a0)
    ld      t1, (C_ODCID + QUIC_CID_ID + 16)(a7)
    bne     t0, t1, 2f
    ld      t0, 0(a2)
    ld      t1, C_ADDR(a7)
    bne     t0, t1, 2f
    ld      t0, 8(a2)
    ld      t1, (C_ADDR + 8)(a7)
    bne     t0, t1, 2f
    ld      t0, 16(a2)
    ld      t1, (C_ADDR + 16)(a7)
    bne     t0, t1, 2f
    ld      t0, 24(a2)
    ld      t1, (C_ADDR + 24)(a7)
    bne     t0, t1, 2f
    sub     a7, a7, a3
    j       9f
2:  add     a7, a7, t2
    addi    a6, a6, -1
    j       1b
7:  li      a0, 1
    ret
8:  li      a7, 0
9:  sd      a7, 0(a5)
    li      a0, 0
    ret
END_FUNCTION quic_conn_find_odcid
    .option pop

/* RFC 9002 §6.2.1. Arguments: connection slot, space word, period output word. */
LOCAL_FUNCTION quic_pto_period
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    li      a3, SPACE_APP
    bltu    a3, a1, 9f
    addi    a5, a0, 2047
    ld      a3, (C_RTT_VAR - 2047)(a5)
    srli    a4, a3, 62
    bnez    a4, 9f
    slli    a3, a3, 2
    li      a4, 1000
    bgeu    a3, a4, 1f
    mv      a3, a4
1:  ld      a4, (C_RTT_SMOOTH - 2047)(a5)
    add     a6, a3, a4
    bltu    a6, a3, 9f
    li      a4, SPACE_APP
    bne     a1, a4, 2f
    ld      a4, (C_P_ACK_DELAY - 2047)(a5)
    add     a3, a6, a4
    bltu    a3, a6, 9f
    mv      a6, a3
2:  ld      a4, (C_PTO_COUNT - 2047)(a5)
    li      a3, 64
    bgeu    a4, a3, 9f
    sll     a3, a6, a4
    srl     a4, a3, a4
    bne     a4, a6, 9f
    sd      a3, 0(a2)
    li      a0, QUIC_OK
    ret
9:  li      a0, QUIC_INVALID_ARGUMENT
    ret
END_FUNCTION quic_pto_period

/*
 * quic_conn_close(conn, now, error, reason) -> status: queue a local
 * CONNECTION_CLOSE and stay closing for three probe timeouts.
 */
LOCAL_FUNCTION quic_conn_close
    .option push
    .option norvc
    UNWIND_END_PROLOGUE
    ld      t0, C_STATE(a0)
    li      t1, CS_CLOSING
    bgeu    t0, t1, 9f
    ld      t0, 0(a2)
    sd      t0, C_ERROR(a0)
    ld      t0, C_REASON(a0)
    bnez    t0, 1f
    ld      t0, 0(a3)
    sd      t0, C_REASON(a0)
1:  li      t0, CS_CLOSING
    sd      t0, C_STATE(a0)
    ld      t0, C_FLAGS(a0)
    ORV     t0, (CF_CLOSE_FRAME | CF_GONE)
    sd      t0, C_FLAGS(a0)
    j       quic_close_timer
9:  li      a0, QUIC_OK
    ret
    .option pop
END_FUNCTION quic_conn_close

/* Preserve the verified drain and close-timer layout. */
.space 42

/*
 * quic_conn_drain(conn, now, error) -> status: the peer closed, or a stateless reset came: the
 * connection drains for three probe timeouts and sends nothing (RFC 9000
 * section 10.2.2).
 */
LOCAL_FUNCTION quic_conn_drain
    .option push
    .option norvc
    UNWIND_END_PROLOGUE
    ld      t0, C_STATE(a0)
    li      t1, CS_DRAINING
    bgeu    t0, t1, 9f
    li      t1, CS_CLOSING
    beq     t0, t1, 1f
    ld      t0, 0(a2)
    sd      t0, C_ERROR(a0)
1:  li      t0, CS_DRAINING
    sd      t0, C_STATE(a0)
    ld      t0, C_FLAGS(a0)
    ORV     t0, CF_GONE
    BICV    t0, CF_CLOSE_FRAME
    sd      t0, C_FLAGS(a0)
    j       quic_close_timer
9:  li      a0, QUIC_OK
    ret
    .option pop
END_FUNCTION quic_conn_drain

/* Keep the checked timer's PC-relative call to quic_pto_period unchanged. */
.space 48

/* Install a three-PTO deadline from an explicit clock snapshot. */
LOCAL_FUNCTION quic_close_timer
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    li      t0, SPACE_APP
    sd      t0, 24(sp)
    SDX     zero, a0, C_PTO_COUNT
    addi    a1, sp, 24
    addi    a2, sp, 32
    call    quic_pto_period
    bnez    a0, 1f
    ld      t1, 32(sp)
    ld      a1, 16(sp)
    ld      t0, 0(a1)
    add     t0, t0, t1
    bltu    t0, t1, 1f
    add     t0, t0, t1
    bltu    t0, t1, 1f
    add     t0, t0, t1
    bltu    t0, t1, 1f
    li      t1, NONE
    bne     t0, t1, 2f
1:  li      t0, (NONE - 1)
2:  ld      a1, 8(sp)
    SDX     t0, a1, C_CLOSE_AT
    li      t0, NONE
    SDX     t0, a1, C_LOSS_AT
    SDX     t0, a1, C_PING_AT
    li      a0, QUIC_OK
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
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
    mv      s9, a0
    ld      s1, QDS_CONN(a1)
    add     s1, s9, s1
    mv      s2, a1
    addi    a0, s2, QDS_SPACE
    addi    a1, sp, FL
    call    quic_space
    ld      s3, FL(sp)
    add     s3, s1, s3
    ld      t0, SP_FLAGS(s3)
    andi    t0, t0, SPF_DISCARDED
    bnez    t0, 9f
    li      t0, SPF_DISCARDED
    sd      t0, SP_FLAGS(s3)
    mv      a0, s9
    mv      a1, s2
    call    quic_drop_space_records
    ld      a0, SP_CTX(s3)
    HEAP_FREE 0
    ld      a0, SP_CRX(s3)
    HEAP_FREE 0
    sd      zero, SP_CTX(s3)
    sd      zero, SP_CRX(s3)
    sd      zero, SP_CTX_LEN(s3)
    sd      zero, SP_CTX_SENT(s3)
    sd      zero, SP_ACK_COUNT(s3)
    li      t0, NONE
    sd      t0, SP_ACK_AT(s3)
    sd      t0, SP_LOSS_TIME(s3)
    sd      t0, SP_LAST_ELICIT(s3)
    SDX     zero, s1, C_PTO_COUNT
    mv      a0, s1
    addi    a1, s9, ST_NOW
    call    quic_set_loss_timer
9:  LEAVE   HEAP_FREE_LOCALS
END_FUNCTION quic_discard_space

/*
 * quic_confirm(state, connection) -> status. Confirm a client handshake,
 * discard the Handshake space and release the TLS block.
 */
LOCAL_FUNCTION quic_confirm
    ENTER   HEAP_FREE_LOCALS, 0, 2
    mv      s2, a0
    ld      s1, 0(a1)
    sd      s1, FL(sp)
    add     s1, s1, s2
    ld      t0, C_FLAGS(s1)
    ori     t0, t0, CF_CONFIRMED
    sd      t0, C_FLAGS(s1)
    li      t1, SPACE_HANDSHAKE
    sd      t1, (FL+8)(sp)
    addi    a1, sp, FL
    call    quic_discard_space
    LDX     a0, s1, C_TLS
    sd      a0, FL(sp)
    addi    a1, sp, FL
    mv      a0, s2
    call    quic_heap_free
    SDX     zero, s1, C_TLS
    li      a0, QUIC_OK
    LEAVE   HEAP_FREE_LOCALS, 0, 2
END_FUNCTION quic_confirm

/*
 * Restart from the explicit connection, clock word and keep-alive word.
 * UINT64_MAX / 1000 bounds the millisecond values before conversion.
 */
LOCAL_FUNCTION quic_idle_reset
    .option push
    .option norvc
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    sd      a2, 24(sp)
    addi    a3, a0, 2047
    ld      t0, (C_IDLE_US - 2047)(a3)
    ld      t1, C_P_IDLE(a0)
    li      t2, 0x4189374bc6a7ef
    bltu    t2, t1, 1f
    li      t2, 1000
    mul     t1, t1, t2
    j       2f
1:  li      t1, NONE
2:  beqz    t0, 3f
    beqz    t1, 10f
    bgeu    t0, t1, 3f
10: mv      t1, t0
3:  beqz    t1, 5f
    sd      t1, 32(sp)
    li      t0, SPACE_APP
    sd      t0, 40(sp)
    addi    a1, sp, 40
    addi    a2, sp, 48
    call    quic_pto_period
    bnez    a0, 4f
    ld      t1, 48(sp)
    ld      t2, 32(sp)
    add     t0, t1, t1
    bltu    t0, t1, 4f
    add     t0, t0, t1
    bltu    t0, t1, 4f
    bgeu    t0, t2, 11f
    mv      t0, t2
11: ld      a1, 16(sp)
    ld      t1, 0(a1)
    add     t0, t0, t1
    bltu    t0, t1, 4f
    li      t1, NONE
    bne     t0, t1, 6f
4:  li      t0, (NONE - 1)
    j       6f
5:  li      t0, NONE
6:  ld      a0, 8(sp)
    addi    a3, a0, 2047
    sd      t0, (C_IDLE_AT - 2047)(a3)
    ld      a2, 24(sp)
    ld      t0, 0(a2)
    beqz    t0, 8f
    li      t2, 0x4189374bc6a7ef
    bltu    t2, t0, 7f
    li      t2, 1000
    mul     t0, t0, t2
    ld      a1, 16(sp)
    ld      t1, 0(a1)
    add     t0, t0, t1
    bltu    t0, t1, 7f
    li      t1, NONE
    bne     t0, t1, 9f
7:  li      t0, (NONE - 1)
    j       9f
8:  li      t0, NONE
9:  sd      t0, (C_PING_AT - 2047)(a3)
    li      a0, QUIC_OK
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 64
    UNWIND_FREE 64
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION quic_idle_reset

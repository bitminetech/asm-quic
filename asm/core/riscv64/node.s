/*
 * The node: the state size and layout, init, and the step: event checks,
 * events, timers, what the application hears, datagrams out, and the wakeup.
 */

.set EVENT_ROOM, 256                    /* the action bytes an event may add itself */

/* ---------------------------------------------------------------- Layout */

/*
 * quic_layout(config, extents, layout) -> status.
 * The connection table starts at ST_FIXED and the heap at a multiple of 64.
 */
LOCAL_FUNCTION quic_layout
    UNWIND_END_PROLOGUE
    ld      t0, QUIC_LAYOUT_RESULT_EXTENT(a1)
    li      t1, QUIC_LAYOUT_RESULT_SIZE
    bltu    t0, t1, 7f
    ld      t0, QUIC_LAYOUT_CONFIG_EXTENT(a1)
    li      t1, QUIC_CFG_SIZE
    bltu    t0, t1, 8f
    ld      t0, QUIC_CFG_SIZE_FIELD(a0)
    li      t1, QUIC_CFG_SIZE
    bltu    t0, t1, 8f
    ld      t0, QUIC_CFG_VERSION(a0)
    li      t1, QUIC_VERSION
    bne     t0, t1, 8f
    ld      t0, QUIC_CFG_KEY_TYPE(a0)
    li      t1, QUIC_KEY_ED25519
    beq     t0, t1, 1f
    li      t1, QUIC_KEY_SECP256K1
    bne     t0, t1, 8f
1:  ld      t0, QUIC_CFG_CONNS(a0)
    beqz    t0, 8f
    li      a7, 65536
    bgeu    t0, a7, 8f
    ld      t1, QUIC_CFG_STREAMS(a0)
    beqz    t1, 8f
    li      a7, (1 << 20)
    bltu    a7, t1, 8f
    ld      t2, QUIC_CFG_HEAP(a0)
    li      a7, (1 << 16)
    bltu    t2, a7, 8f
    li      a7, 1
    slli    a7, a7, 40
    bltu    a7, t2, 8f
    addi    a6, t2, -1
    and     a6, t2, a6
    bnez    a6, 8f                          # a power of two
    ld      a6, QUIC_CFG_IDLE(a0)
    li      a7, 1
    slli    a7, a7, 40
    bgeu    a6, a7, 8f
    ld      a6, QUIC_CFG_HANDSHAKE(a0)
    beqz    a6, 8f
    bgeu    a6, a7, 8f
    ld      a6, QUIC_CFG_KEEP_ALIVE(a0)
    bgeu    a6, a7, 8f
    li      a7, 1
    slli    a7, a7, 60
    ld      a6, QUIC_CFG_MAX_DATA(a0)
    bgeu    a6, a7, 8f
    ld      a6, QUIC_CFG_STREAM_DATA(a0)
    bgeu    a6, a7, 8f
    ld      a6, QUIC_CFG_MAX_STREAMS(a0)
    bgeu    a6, a7, 8f
    ld      a6, QUIC_CFG_STREAM_QUEUE(a0)
    beqz    a6, 8f
    ld      a6, QUIC_CFG_FLAGS(a0)
    li      a7, QUIC_CFG_ACCEPT
    bltu    a7, a6, 8f
    ld      a6, QUIC_CFG_KEY_UPDATE(a0)
    li      a7, (1 << 23)
    bgeu    a6, a7, 8f
    ld      a6, QUIC_CFG_SENT(a0)
    li      a7, 16
    bltu    a6, a7, 8f
    li      a7, 65536
    bltu    a7, a6, 8f
    mv      a3, a2
    li      a7, C_SIZE
    mul     a1, t0, a7
    li      a7, ST_FIXED
    add     a1, a1, a7                      # the stream table
    li      a7, S_SIZE
    mul     a2, t1, a7
    add     a2, a2, a1
    addi    a2, a2, 63
    andi    a2, a2, -64                     # the heap
    add     a0, a2, t2
    sd      a0, QUIC_LAYOUT_STATE_SIZE(a3)
    li      a7, ST_FIXED
    sd      a7, QUIC_LAYOUT_CONNECTION_OFFSET(a3)
    sd      a1, QUIC_LAYOUT_STREAM_OFFSET(a3)
    sd      a2, QUIC_LAYOUT_HEAP_OFFSET(a3)
    li      a0, QUIC_OK
    ret
7:  li      a0, QUIC_BUFFER_TOO_SMALL
    ret
8:  li      a0, QUIC_INVALID_CONFIG
    ret
END_FUNCTION quic_layout

/* quic_state_size(config, size) -> status: the bytes of the state quic_init builds. */
FUNCTION quic_state_size
    ENTER   0, 48
    mv      s1, a1
    addi    a1, sp, FL
    addi    a2, a1, QUIC_LAYOUT_EXTENTS_SIZE
    li      t0, QUIC_CFG_SIZE
    sd      t0, QUIC_LAYOUT_CONFIG_EXTENT(a1)
    li      t0, QUIC_LAYOUT_RESULT_SIZE
    sd      t0, QUIC_LAYOUT_RESULT_EXTENT(a1)
    call    quic_layout
    bnez    a0, 9f
    ld      t0, (FL + QUIC_LAYOUT_EXTENTS_SIZE + QUIC_LAYOUT_STATE_SIZE)(sp)
    sd      t0, 0(s1)
9:  LEAVE   0, 48
END_FUNCTION quic_state_size

/*
 * quic_init(config, state) -> status: a node with no connections: the tables,
 * the heap as one free block, the DRBG from the seed, the host public key and
 * its protobuf, a P-256 key and our certificate.
 * s1 config, s2 state (also s9), s3 size, s4 stream table, s5 heap.
 */
.set IN_PUB, 0                          /* 72 bytes */
.set IN_FRAME, 80
FUNCTION quic_init
    ENTER   COPY_LOCALS, IN_FRAME
    mv      s1, a0
    mv      s2, a1
    mv      s9, a1
    addi    a1, sp, (FL + IN_PUB)
    addi    a2, a1, QUIC_LAYOUT_EXTENTS_SIZE
    li      t0, QUIC_CFG_SIZE
    sd      t0, QUIC_LAYOUT_CONFIG_EXTENT(a1)
    li      t0, QUIC_LAYOUT_RESULT_SIZE
    sd      t0, QUIC_LAYOUT_RESULT_EXTENT(a1)
    call    quic_layout
    bnez    a0, 9f
    ld      s3, (FL + IN_PUB + QUIC_LAYOUT_EXTENTS_SIZE + QUIC_LAYOUT_STATE_SIZE)(sp)
    ld      s4, (FL + IN_PUB + QUIC_LAYOUT_EXTENTS_SIZE + QUIC_LAYOUT_STREAM_OFFSET)(sp)
    ld      s5, (FL + IN_PUB + QUIC_LAYOUT_EXTENTS_SIZE + QUIC_LAYOUT_HEAP_OFFSET)(sp)
    ld      t0, ST_SIZE(s2)
    li      a0, QUIC_BUFFER_TOO_SMALL
    bltu    t0, s3, 9f
    /* The host key: secp256k1 must be from 1 to n - 1. */
    ld      t0, QUIC_CFG_KEY_TYPE(s1)
    li      t1, QUIC_KEY_SECP256K1
    bne     t0, t1, 1f
    addi    a0, s1, QUIC_CFG_KEY
    addi    a1, sp, (FL + IN_PUB)
    CALL_GLOBAL crypto_secp256k1_public_key
    mv      t0, a0
    li      a0, QUIC_INVALID_KEY
    bnez    t0, 9f
1:  ld      s6, ST_SIZE(s2)                 # the state: zero, then its fields
    addi    a0, s2, 8
    addi    a1, s5, -8
    ZERO_BYTES 0, IN_FRAME
    sd      s6, ST_SIZE(s2)
    li      t0, QUIC_VERSION
    sd      t0, ST_VERSION(s2)
    addi    a0, s2, ST_CONFIG
    mv      a1, s1
    li      a2, QUIC_CFG_SIZE
    COPY_BYTES 0, IN_FRAME
    li      t0, ST_FIXED
    sd      t0, ST_CONN_OFF(s2)
    ld      t0, QUIC_CFG_CONNS(s1)
    sd      t0, ST_CONN_COUNT(s2)
    sd      s4, ST_STREAM_OFF(s2)
    ld      t0, QUIC_CFG_STREAMS(s1)
    sd      t0, ST_STREAM_COUNT(s2)
    sd      s5, ST_HEAP_OFF(s2)
    ld      t0, QUIC_CFG_HEAP(s1)
    sd      t0, ST_HEAP_SIZE(s2)
    addi    t1, s2, ST_HEAP_FREE            # the heap: one free block of the top order
    li      t2, 64
    li      t3, NONE
2:  sd      t3, 0(t1)
    addi    t1, t1, 8
    addi    t2, t2, -1
    bnez    t2, 2b
    li      t4, 0                           # the order: log2 of the heap size
21: srl     t5, t0, t4
    li      a0, 1
    beq     t5, a0, 22f
    addi    t4, t4, 1
    j       21b
22: add     t5, s2, s5
    sw      t4, HB_ORDER(t5)
    li      a0, 1
    sw      a0, HB_FREE(t5)
    sd      t3, HB_NEXT(t5)
    sd      t3, HB_PREV(t5)
    addi    t1, s2, ST_HEAP_FREE
    slli    a0, t4, 3
    add     t1, t1, a0
    sd      zero, 0(t1)
    /* The DRBG key: the seed. */
    addi    a0, s2, ST_DRBG_KEY
    addi    a1, s1, QUIC_CFG_SEED
    li      a2, 32
    COPY_BYTES 0, IN_FRAME
    /* The host public key and its protobuf: 0x08 type 0x12 length key. */
    ld      t0, QUIC_CFG_KEY_TYPE(s1)
    li      t1, QUIC_KEY_ED25519
    bne     t0, t1, 3f
    addi    a0, s1, QUIC_CFG_KEY
    addi    a1, s2, ST_HOST_PUB
    CALL_GLOBAL crypto_ed25519_public_key
    li      s6, 32
    j       4f
3:  addi    a0, s1, QUIC_CFG_KEY
    addi    a1, s2, ST_HOST_PUB
    CALL_GLOBAL crypto_secp256k1_public_key
    li      s6, 33
4:  li      t0, 0x08
    sb      t0, ST_HOST_PROTO(s2)
    ld      t0, QUIC_CFG_KEY_TYPE(s1)
    sb      t0, (ST_HOST_PROTO + 1)(s2)
    li      t0, 0x12
    sb      t0, (ST_HOST_PROTO + 2)(s2)
    sb      s6, (ST_HOST_PROTO + 3)(s2)
    addi    a0, s2, (ST_HOST_PROTO + 4)
    addi    a1, s2, ST_HOST_PUB
    mv      a2, s6
    COPY_BYTES 0, IN_FRAME
    addi    t0, s6, 4
    sd      t0, ST_HOST_PROTO_LEN(s2)
    /* The certificate key: drawn until it is from 1 to n - 1. */
5:  addi    a0, s2, ST_CERT_PRIV
    li      a1, 32
    call    quic_random
    addi    a0, s2, ST_CERT_PRIV
    addi    a1, sp, (FL + IN_PUB)
    CALL_GLOBAL crypto_p256_public_key
    bnez    a0, 5b
    call    quic_cert_build
    li      a0, QUIC_OK
9:  LEAVE   COPY_LOCALS, IN_FRAME
END_FUNCTION quic_init

/* ---------------------------------------------------------------- Event checks */

/* quic_check_addr(addr, valid) -> 0. Family 4 and 6 differ only at bit 1. */
LOCAL_FUNCTION quic_check_addr
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a2, QUIC_ADDR_FAMILY(a0)
    andi    a2, a2, -3
    xori    a2, a2, 4
    ld      a3, QUIC_ADDR_PORT(a0)
    srli    a3, a3, 16
    or      a2, a2, a3
    seqz    a2, a2
    sd      a2, 0(a1)
    li      a0, 0
    ret
    .option pop
END_FUNCTION quic_check_addr

/* quic_check_event(event, room, valid) -> status. Pass the output directly
 * to the address validator for DATAGRAM and DIAL. */
LOCAL_FUNCTION quic_check_event
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    ld      t2, 0(a1)
    li      t0, 16
    bltu    t2, t0, 8f
    ld      t3, QUIC_EV_SIZE(a0)
    bltu    t3, t0, 8f
    andi    t1, t3, 7
    bnez    t1, 8f
    bltu    t2, t3, 8f
    ld      t0, QUIC_EV_KIND(a0)
    li      t1, QUIC_EVENT_DATAGRAM
    beq     t0, t1, 1f
    li      t1, QUIC_EVENT_DIAL
    beq     t0, t1, 2f
    li      t1, QUIC_EVENT_OPEN_STREAM
    beq     t0, t1, 3f
    li      t1, QUIC_EVENT_STREAM_WRITE
    beq     t0, t1, 4f
    li      t1, QUIC_EVENT_STREAM_CLOSE
    beq     t0, t1, 5f
    li      t1, QUIC_EVENT_STREAM_RESET
    beq     t0, t1, 6f
    li      t1, QUIC_EVENT_CLOSE
    beq     t0, t1, 6f
    j       8f
1:  li      t1, QUIC_EV_DATA                # DATAGRAM
    bltu    t3, t1, 8f
    ld      t0, QUIC_EV_COUNT(a0)
    li      t1, 65536
    bgeu    t0, t1, 8f
    addi    t0, t0, QUIC_EV_DATA
    bltu    t3, t0, 8f
    addi    a0, a0, QUIC_EV_ADDR
    mv      a1, a2
    call    quic_check_addr
    j       9f
2:  li      t1, QUIC_EV_DIAL_SIZE           # DIAL
    bne     t3, t1, 8f
    ld      t0, QUIC_EV_PEER_LEN(a0)
    li      t1, QUIC_PEER_MAX
    bltu    t1, t0, 8f
    addi    a0, a0, QUIC_EV_DIAL_ADDR
    mv      a1, a2
    call    quic_check_addr
    j       9f
3:  li      t1, QUIC_EV_OPEN_SIZE
    bne     t3, t1, 8f
    j       7f
4:  li      t1, QUIC_EV_WRITE_DATA          # STREAM_WRITE
    bltu    t3, t1, 8f
    ld      t0, QUIC_EV_WRITE_COUNT(a0)
    sub     t1, t3, t1
    bltu    t1, t0, 8f
    j       7f
5:  li      t1, QUIC_EV_STREAM_SIZE
    bne     t3, t1, 8f
    j       7f
6:  li      t1, QUIC_EV_CLOSE_SIZE          # STREAM_RESET, CLOSE: a code below 2^62
    bne     t3, t1, 8f
    ld      t0, QUIC_EV_CODE(a0)
    srli    t0, t0, 62
    bnez    t0, 8f
7:  li      t0, 1
    j       10f
8:  li      t0, 0
10: sd      t0, 0(a2)
    li      a0, 0
9:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_check_event
.space 32

/* ---------------------------------------------------------------- The step */

/*
 * quic_step(state, tick, events, scratch, actions, result) -> status: the
 * events in order while the action room allows, the timers, what the
 * application hears, the datagrams, and one WAKEUP last.
 * s9 state, s10 scratch; s1 tick, s2 events, s3 actions, s4 result,
 * s5 position, s6 end, s7 handled.
 */
FUNCTION quic_step
    ENTER   32
    mv      s9, a0
    mv      s1, a1
    mv      s2, a2
    mv      s10, a3
    mv      s3, a4
    mv      s4, a5
    ld      t0, SC_SIZE(s10)
    li      t1, QUIC_SCRATCH_SIZE
    li      a0, QUIC_BUFFER_TOO_SMALL
    bltu    t0, t1, 9f
    ld      t0, QUIC_BL_SIZE(s3)
    li      t1, (QUIC_BL_FIXED + QUIC_ACTIONS_MIN)
    bltu    t0, t1, 9f
    /* Every event first. */
    li      a0, QUIC_INVALID_EVENT
    ld      t0, QUIC_BL_OFFSET(s2)
    ld      t1, QUIC_BL_COUNT(s2)
    ld      t2, QUIC_BL_SIZE(s2)
    li      t3, QUIC_BL_FIXED
    bltu    t0, t3, 9f
    andi    t3, t0, 7
    bnez    t3, 9f
    bltu    t2, t0, 9f
    sub     t3, t2, t0
    bltu    t3, t1, 9f
    add     s5, s2, t0
    add     s6, s5, t1
1:  bgeu    s5, s6, 2f
    mv      a0, s5
    sub     a1, s6, s5
    .option push
    .option norvc
    sd      a1, FL(sp)
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_check_event
    ld      a0, (FL + 8)(sp)
    .option pop
    beqz    a0, 8f
    ld      t0, QUIC_EV_SIZE(s5)
    add     s5, s5, t0
    j       1b
2:  /* Commit: nothing fails from here. */
    sd      s3, SC_ACTIONS(s10)
    li      t0, QUIC_BL_FIXED
    sd      t0, QUIC_BL_OFFSET(s3)
    sd      zero, QUIC_BL_COUNT(s3)
    li      t0, QUIC_ACT_WAKEUP_SIZE
    sd      t0, SC_RESERVE(s10)
    li      t0, NONE
    sd      t0, SC_WAKE(s10)
    ld      t0, QUIC_TICK_NOW(s1)
    ld      t1, ST_NOW(s9)
    bltu    t1, t0, 21f
    mv      t0, t1
21: sd      t0, ST_NOW(s9)
    ld      t0, QUIC_TICK_UNIX(s1)
    sd      t0, ST_UNIX(s9)
    addi    a0, s1, QUIC_TICK_ENTROPY
    call    quic_reseed
    li      s7, 0
    ld      t0, QUIC_BL_OFFSET(s2)
    add     s5, s2, t0
3:  bgeu    s5, s6, 4f
    ld      a0, SC_ACTIONS(s10)
    addi    a1, s10, SC_RESERVE
    addi    a2, s10, SC_ROOM
    call    quic_room
    ld      a0, SC_ROOM(s10)
    li      t0, EVENT_ROOM
    bltu    a0, t0, 4f
    mv      a0, s5
    call    quic_event
    ld      t0, QUIC_EV_SIZE(s5)
    add     s5, s5, t0
    addi    s7, s7, 1
    j       3b
4:  sd      s7, QUIC_RESULT_HANDLED(s4)
    call    quic_connections
    bgeu    s5, s6, 5f                      # events left: the next step is due now
    addi    a0, s9, ST_NOW
    addi    a1, s10, SC_WAKE
    call    quic_wake_at
5:  sd      zero, SC_RESERVE(s10)
    li      a0, QUIC_ACTION_WAKEUP
    li      a1, QUIC_ACT_WAKEUP_SIZE
    APPEND_ACTION (FL), 52f
    ld      t0, SC_WAKE(s10)
    ld      t1, ST_NOW(s9)
    li      t2, 60000000
    add     t1, t1, t2
    bltu    t0, t1, 51f
    mv      t0, t1
51: sd      t0, QUIC_ACT_TIME(a0)
52: li      a0, QUIC_OK
    j       9f
8:  li      a0, QUIC_INVALID_EVENT
9:  LEAVE   32
END_FUNCTION quic_step

/* quic_event(event): hands one event to the function of its kind. */
LOCAL_FUNCTION quic_event
    ENTER   0
    ld      t0, QUIC_EV_KIND(a0)
    li      t1, QUIC_EVENT_DATAGRAM
    bne     t0, t1, 1f
    mv      a1, a0
    mv      a0, s9
    mv      a2, s10
    ld      a3, SC_ACTIONS(s10)
    call    quic_on_datagram
    j       9f
1:  li      t1, QUIC_EVENT_DIAL
    bne     t0, t1, 2f
    call    quic_on_dial
    j       9f
2:  mv      a1, s9
    li      t1, QUIC_EVENT_OPEN_STREAM
    bne     t0, t1, 3f
    ld      a2, SC_ACTIONS(s10)
    call    quic_on_open_stream
    j       9f
3:  li      t1, QUIC_EVENT_STREAM_WRITE
    bne     t0, t1, 4f
    call    quic_on_stream_write
    j       9f
4:  mv      a1, s9
    li      t1, QUIC_EVENT_STREAM_CLOSE
    bne     t0, t1, 5f
    call    quic_on_stream_close
    j       9f
5:  li      t1, QUIC_EVENT_STREAM_RESET
    bne     t0, t1, 6f
    call    quic_on_stream_reset
    j       9f
6:  call    quic_on_close
9:  LEAVE   0
END_FUNCTION quic_event

/*
 * quic_on_dial(event): a client connection: a random first DCID of 8 bytes,
 * its Initial keys, and a ClientHello; DIAL_FAILED with QUIC_ERR_LIMIT when
 * no slot or heap is free.
 */
LOCAL_FUNCTION quic_on_dial
    ENTER   COPY_LOCALS + 16 + 32
    mv      s5, a0
    li      t0, 0
    sd      t0, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_conn_new
    ld      a0, (FL + 8)(sp)
    beqz    a0, 8f
    add     s1, s9, a0
    ld      t0, QUIC_EV_TAG(s5)
    sd      t0, C_TAG(s1)
    ld      t0, QUIC_EV_DIAL_SOCKET(s5)
    sd      t0, C_SOCKET(s1)
    addi    a0, s1, C_ADDR
    addi    a1, s5, QUIC_EV_DIAL_ADDR
    li      a2, QUIC_ADDR_SIZE
    COPY_BYTES 0
    li      t0, 8
    sd      t0, (C_ODCID + QUIC_CID_LENGTH)(s1)
    addi    a0, s1, (C_ODCID + QUIC_CID_ID)
    li      a1, 8
    call    quic_random
    addi    a0, s1, C_RCID
    addi    a1, s1, C_ODCID
    li      a2, QUIC_CID_SIZE
    COPY_BYTES 0
    addi    a0, s1, C_ODCID
    call    quic_initial_install
    LDX     s2, s1, C_TLS
    add     s2, s9, s2
    ld      a2, QUIC_EV_PEER_LEN(s5)
    sd      a2, T_PID_LEN(s2)
    addi    a0, s2, T_PID
    addi    a1, s5, QUIC_EV_PEER
    COPY_BYTES 0
    call    quic_tls_start
    beqz    a0, 1f
    sd      a0, (FL + COPY_LOCALS)(sp)
    li      t0, QUIC_ERR_PROTOCOL
    sd      t0, (FL + COPY_LOCALS + 8)(sp)
    mv      a0, s1
    addi    a1, s9, ST_NOW
    addi    a2, sp, (FL + COPY_LOCALS)
    addi    a3, sp, (FL + COPY_LOCALS + 8)
    call    quic_conn_close
1:  mv      a0, s1
    addi    a1, s9, ST_NOW
    addi    a2, s9, (ST_CONFIG + QUIC_CFG_KEEP_ALIVE)
    call    quic_idle_reset
    j       9f
8:  li      a0, QUIC_ACTION_DIAL_FAILED
    li      a1, QUIC_ACT_CLOSED_SIZE
    APPEND_ACTION (FL + COPY_LOCALS + 16), 9f
    ld      t0, QUIC_EV_TAG(s5)
    sd      t0, QUIC_ACT_TAG(a0)
    li      t0, QUIC_ERR_LIMIT
    sd      t0, QUIC_ACT_REASON(a0)
9:  LEAVE   COPY_LOCALS + 16 + 32
END_FUNCTION quic_on_dial

/* quic_on_close(event, state) -> status. Reuse the lookup output for
 * the local reason after resolving a live, pre-closing connection. */
LOCAL_FUNCTION quic_on_close
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    mv      a2, a0
    mv      a0, a1
    sd      a0, 8(sp)
    sd      a2, 16(sp)
    addi    a1, a2, QUIC_EV_CONN
    mv      a2, sp
    call    quic_conn
    ld      a1, 0(sp)
    beqz    a1, 9f
    ld      a2, 8(sp)
    add     t2, a2, a1
    ld      t0, C_STATE(t2)
    li      t1, CS_CLOSING
    bgeu    t0, t1, 9f
    ld      t0, C_FLAGS(t2)
    ori     t0, t0, CF_APP_CLOSE
    sd      t0, C_FLAGS(t2)
    li      t0, QUIC_ERR_LOCAL
    sd      t0, 0(sp)
    mv      a0, t2
    addi    a1, a2, ST_NOW
    ld      a2, 16(sp)
    addi    a2, a2, QUIC_EV_CODE
    mv      a3, sp
    call    quic_conn_close
9:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_on_close
/* Preserve the timer entry after passing the notification arguments. */
.space 24

/* ---------------------------------------------------------------- Connections each step */

/*
 * quic_connections(): for each connection in use: its timers, what the
 * application hears, its datagrams, its deadline; a connection that is over
 * is freed once the application heard it.
 * s2 index, s1 the connection.
 */
LOCAL_FUNCTION quic_connections
    ENTER   CONN_PTR_LOCALS, 0, 1
    li      s2, 0
1:  ld      t0, ST_CONN_COUNT(s9)
    bgeu    s2, t0, 9f
    mv      a0, s2
    CONN_PTR
    mv      s1, a0
    addi    s2, s2, 1
    lwu     t0, C_USED(s1)
    beqz    t0, 1b
    call    quic_conn_timers
    mv      a0, s9
    addi    a1, sp, (FL + 8)
    addi    a2, s10, SC_RESERVE
    ld      a3, SC_ACTIONS(s10)
    call    quic_conn_tell
    ld      t0, C_STATE(s1)
    li      t1, CS_DONE
    bne     t0, t1, 2f
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_GONE
    bnez    t0, 3f                          # not heard yet: wait
    mv      a0, s9
    addi    a1, sp, (FL + 8)
    call    quic_conn_free
    j       1b
2:  mv      a0, s9
    addi    a1, sp, (FL + 8)
    mv      a2, s10
    call    quic_conn_output
3:  mv      a0, s1
    mv      a1, s9
    addi    a2, s10, SC_WAKE
    call    quic_conn_deadline
    j       1b
9:  LEAVE   CONN_PTR_LOCALS, 0, 1
END_FUNCTION quic_connections

/*
 * quic_conn_timers(): the end of closing or draining, the handshake deadline,
 * the idle timeout, the loss detection timer, the keep-alive and the end of
 * the previous receive keys. s1 the connection.
 */
LOCAL_FUNCTION quic_conn_timers
    ENTER   16, 0, 1
    ld      s2, ST_NOW(s9)
    ld      t0, C_STATE(s1)
    li      t1, CS_DONE
    beq     t0, t1, 9f
    li      t1, CS_CLOSING
    bltu    t0, t1, 1f
    LDX     t1, s1, C_CLOSE_AT
    bltu    s2, t1, 9f
    li      t0, CS_DONE
    sd      t0, C_STATE(s1)
    j       9f
1:  ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_COMPLETE
    bnez    t0, 2f
    CFG     t1, QUIC_CFG_HANDSHAKE
    li      t2, 1000
    mul     t1, t1, t2
    LDX     t2, s1, C_START
    add     t1, t1, t2
    bltu    s2, t1, 2f
    li      t0, QUIC_ERR_HANDSHAKE_TIMEOUT
    j       5f
2:  LDX     t1, s1, C_IDLE_AT
    bltu    s2, t1, 3f
    li      t0, QUIC_ERR_IDLE
5:  ld      t1, C_REASON(s1)                # silently over
    bnez    t1, 51f
    sd      t0, C_REASON(s1)
51: li      t0, CS_DONE
    sd      t0, C_STATE(s1)
    ld      t0, C_FLAGS(s1)
    ori     t0, t0, CF_GONE
    sd      t0, C_FLAGS(s1)
    j       9f
3:  LDX     t1, s1, C_LOSS_AT
    bltu    s2, t1, 4f
    sub     t0, s1, s9
    sd      t0, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    quic_on_loss_timer
4:  LDX     t1, s1, C_PING_AT
    bltu    s2, t1, 6f
    li      t0, NONE
    SDX     t0, s1, C_PING_AT
    ld      t0, C_STATE(s1)
    li      t1, CS_ACTIVE
    bne     t0, t1, 6f
    ld      t0, C_FLAGS(s1)
    ORV     t0, CF_PING
    sd      t0, C_FLAGS(s1)
6:  LDX     t1, s1, C_PREV_UNTIL
    bltu    s2, t1, 7f
    li      t0, NONE
    SDX     t0, s1, C_PREV_UNTIL
7:  call    quic_maybe_key_update
9:  LEAVE   16, 0, 1
END_FUNCTION quic_conn_timers

/*
 * quic_maybe_key_update(): we start a key update (RFC 9001 section 6) once the
 * current key phase carried QUIC_CFG_KEY_UPDATE packets (1000000 when 0, far
 * below the 2^23 packets AES-128-GCM may protect), the handshake is
 * confirmed, the previous keys are gone, and the peer acknowledged a packet
 * of the current phase. s1 the connection.
 */
LOCAL_FUNCTION quic_maybe_key_update
    ENTER   0
    ld      t0, C_STATE(s1)
    li      t1, CS_ACTIVE
    bne     t0, t1, 9f
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_CONFIRMED
    beqz    t0, 9f
    LDX     t0, s1, C_PREV_UNTIL
    li      t1, -1
    bne     t0, t1, 9f
    CFG     t1, QUIC_CFG_KEY_UPDATE
    bnez    t1, 1f
    li      t1, 1000000
1:  LDX     t0, s1, C_PHASE_SENT
    bltu    t0, t1, 9f
    ld      t0, (C_SPACES + 2 * SP_SIZE + SP_LARGEST_ACKED)(s1)
    li      t1, -1
    beq     t0, t1, 9f
    LDX     t1, s1, C_PHASE_FIRST
    bltu    t0, t1, 9f
    call    quic_key_update
    mv      a0, s1
    addi    a1, s9, ST_NOW
    call    quic_phase_start
9:  LEAVE   0
END_FUNCTION quic_maybe_key_update

/* Publish the first local packet number and the previous receive-key deadline. */
LOCAL_FUNCTION quic_phase_start
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    li      t0, SPACE_APP
    sd      t0, 24(sp)
    ld      t0, (C_SPACES + SPACE_APP * SP_SIZE + SP_NEXT_PN)(a0)
    sd      t0, C_PHASE_FIRST(a0)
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
    sd      t0, C_PREV_UNTIL(a1)
    li      a0, QUIC_OK
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_phase_start

/*
 * quic_conn_tell(state, offset, reserve, actions) -> status
 * CONNECTED, then the stream actions, then CLOSED or
 * DIAL_FAILED, while the action room allows. s1 the connection.
 */
LOCAL_FUNCTION quic_conn_tell
    ENTER   COPY_LOCALS + STREAM_PTR_LOCALS + 32
    mv      s9, a0
    ld      s1, 0(a1)
    add     s1, s1, s9
    mv      s3, a2
    mv      s10, a3
    ld      t0, C_FLAGS(s1)
    andi    t1, t0, CF_TELL
    beqz    t1, 2f
    andi    t1, t0, CF_KNOWN
    bnez    t1, 2f
    ld      t1, C_STATE(s1)
    li      t2, CS_ACTIVE
    bne     t1, t2, 2f
    mv      a0, s10
    mv      a1, s3
    addi    a2, sp, FL
    call    quic_room
    ld      a0, FL(sp)
    li      t0, QUIC_ACT_CONNECTED_SIZE
    bltu    a0, t0, 9f
    li      a0, QUIC_ACTION_CONNECTED
    li      a1, QUIC_ACT_CONNECTED_SIZE
    APPEND_ACTION (FL + COPY_LOCALS + STREAM_PTR_LOCALS), 9f, 1
    mv      s2, a0
    mv      a0, s9
    mv      a1, s1
    addi    a2, s2, QUIC_ACT_CONN
    call    quic_conn_handle
    ld      t0, C_TAG(s1)
    sd      t0, QUIC_ACT_TAG(s2)
    ld      t0, C_ROLE(s1)
    xori    t0, t0, 1
    sd      t0, QUIC_ACT_DIRECTION(s2)
    ld      t0, C_SOCKET(s1)
    sd      t0, QUIC_ACT_C_SOCKET(s2)
    addi    a0, s2, QUIC_ACT_C_ADDR
    addi    a1, s1, C_ADDR
    li      a2, QUIC_ADDR_SIZE
    sd      a2, FL(sp)
    addi    a2, sp, FL
    call    quic_copy
    LDX     a2, s1, C_PEER_KEY_LEN
    sd      a2, QUIC_ACT_KEY_LEN(s2)
    addi    a0, s2, QUIC_ACT_KEY
    ADDX    a1, s1, C_PEER_KEY
    sd      a2, FL(sp)
    addi    a2, sp, FL
    call    quic_copy
    ld      t0, C_FLAGS(s1)
    ori     t0, t0, CF_KNOWN
    andi    t0, t0, ~CF_TELL
    sd      t0, C_FLAGS(s1)
2:  ld      t0, C_FLAGS(s1)                 # the streams
    andi    t0, t0, CF_KNOWN
    beqz    t0, 4f
    ld      t1, C_STATE(s1)
    li      t2, CS_ACTIVE
    bne     t1, t2, 4f
    LDX     s2, s1, C_STREAM_HEAD
3:  li      t0, -1
    beq     s2, t0, 4f
    mv      a0, s2
    STREAM_PTR COPY_LOCALS
    ld      s2, S_NEXT(a0)
    sub     t0, s1, s9
    sd      t0, (FL + 16)(sp)              # stream offset already at FL + 24
    ld      t0, 0(s3)
    sd      t0, (FL + 32)(sp)
    mv      a0, s9
    addi    a1, sp, (FL + 16)
    mv      a2, s10
    addi    a3, sp, (FL + 40)
    call    quic_stream_tell
    j       3b
4:  ld      t0, C_FLAGS(s1)                 # the end
    andi    t1, t0, CF_GONE
    beqz    t1, 9f
    ld      t1, C_STATE(s1)
    li      t2, CS_CLOSING
    bltu    t1, t2, 9f
    andi    t1, t0, CF_KNOWN
    bnez    t1, 5f
    ld      t1, C_ROLE(s1)
    bnez    t1, 7f                          # a peer's connection that never came up: nothing to tell
    mv      a0, s10
    mv      a1, s3
    addi    a2, sp, FL
    call    quic_room
    ld      a0, FL(sp)
    li      t0, QUIC_ACT_CLOSED_SIZE
    bltu    a0, t0, 9f
    li      a0, QUIC_ACTION_DIAL_FAILED
    li      a1, QUIC_ACT_CLOSED_SIZE
    APPEND_ACTION (FL + COPY_LOCALS + STREAM_PTR_LOCALS), 9f, 1
    mv      s2, a0
    ld      t0, C_TAG(s1)
    sd      t0, QUIC_ACT_TAG(s2)
    j       6f
5:  mv      a0, s10
    mv      a1, s3
    addi    a2, sp, FL
    call    quic_room
    ld      a0, FL(sp)
    li      t0, QUIC_ACT_CLOSED_SIZE
    bltu    a0, t0, 9f
    li      a0, QUIC_ACTION_CLOSED
    li      a1, QUIC_ACT_CLOSED_SIZE
    APPEND_ACTION (FL + COPY_LOCALS + STREAM_PTR_LOCALS), 9f, 1
    mv      s2, a0
    mv      a0, s9
    mv      a1, s1
    addi    a2, s2, QUIC_ACT_CONN
    call    quic_conn_handle
    ld      t0, C_TAG(s1)
    sd      t0, QUIC_ACT_TAG(s2)
6:  ld      t0, C_REASON(s1)
    sd      t0, QUIC_ACT_REASON(s2)
    ld      t0, C_ERROR(s1)
    sd      t0, QUIC_ACT_ERROR(s2)
7:  ld      t0, C_FLAGS(s1)
    andi    t0, t0, ~CF_GONE
    sd      t0, C_FLAGS(s1)
9:  li      a0, 0
    LEAVE   COPY_LOCALS + STREAM_PTR_LOCALS + 32
END_FUNCTION quic_conn_tell
.space 136  /* retain downstream linked entries */

/*
 * quic_conn_deadline(conn, node, wake) -> status
 * Preserve the three buffer pointers across calls. The handshake candidate
 * is a temporary word in this frame. All other times are borrowed inputs.
 */
LOCAL_FUNCTION quic_conn_deadline
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    ld      t0, C_STATE(s1)
    li      t1, CS_DONE
    bne     t0, t1, 1f
    addi    a0, s2, ST_NOW                  # over, waiting to be heard
    mv      a1, s3
    call    quic_wake_at
    j       9f
1:  ADDX    a0, s1, C_LOSS_AT
    mv      a1, s3
    call    quic_wake_at
    ADDX    a0, s1, C_IDLE_AT
    mv      a1, s3
    call    quic_wake_at
    ADDX    a0, s1, C_CLOSE_AT
    mv      a1, s3
    call    quic_wake_at
    ADDX    a0, s1, C_PING_AT
    mv      a1, s3
    call    quic_wake_at
    ADDX    a0, s1, C_PREV_UNTIL
    mv      a1, s3
    call    quic_wake_at
    ADDX    a0, s1, (C_SPACES + 2 * SP_SIZE + SP_ACK_AT)
    mv      a1, s3
    call    quic_wake_at
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_COMPLETE
    bnez    t0, 9f
    ld      t1, (ST_CONFIG + QUIC_CFG_HANDSHAKE)(s2)
    li      t2, 1000
    mul     t1, t1, t2
    LDX     t2, s1, C_START
    add     a0, t1, t2
    sd      a0, 32(sp)
    addi    a0, sp, 32
    mv      a1, s3
    call    quic_wake_at
9:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_conn_deadline

/* Preserve the next linked entry after shrinking the deadline frame. */
.space 46

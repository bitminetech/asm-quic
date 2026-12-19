/*
 * Receiving (RFC 9000 sections 5, 12, 17 and 19): datagrams, packet headers,
 * finding or making the connection, opening packets with the key phases,
 * Version Negotiation and Retry for a client, and the frames.
 */

.set ERR_FRAME_ENCODING, 0x07
.set ERR_CID_LIMIT, 0x09
.set ERR_NONE, 0x00

/* ---------------------------------------------------------------- Keys */

/*
 * quic_initial_install(dcid): the Initial keys of the connection from a
 * ConnectionId, for its role. x19 the connection.
 */
.set II_KEYS, 0                         /* InitialKeys, 96 bytes */
.set II_FRAME, 96
LOCAL_FUNCTION quic_initial_install
    ENTER   COPY_LOCALS, II_FRAME
    mov     x1, x0
    add     x0, sp, #II_KEYS
    bl      quic_initial_derive
    add     x20, x19, #C_SPACES             /* the Initial space */
    ldr     x9, [x19, #C_ROLE]
    add     x21, sp, #(II_KEYS + QUIC_INITIAL_CLIENT)
    add     x22, sp, #(II_KEYS + QUIC_INITIAL_SERVER)
    cmp     x9, #0
    csel    x1, x22, x21, eq                /* receive: the peer's keys */
    add     x0, x20, #SP_RX_KEYS
    mov     x2, #QUIC_KEYS_SIZE
    COPY_BYTES 0, II_FRAME
    ldr     x9, [x19, #C_ROLE]
    cmp     x9, #0
    csel    x1, x21, x22, eq
    add     x0, x20, #SP_TX_KEYS
    mov     x2, #QUIC_KEYS_SIZE
    COPY_BYTES 0, II_FRAME
    ldr     x9, [x20, #SP_FLAGS]
    orr     x9, x9, #(SPF_RX | SPF_TX)
    str     x9, [x20, #SP_FLAGS]
    LEAVE   COPY_LOCALS, II_FRAME
END_FUNCTION quic_initial_install

/* quic_cid_put(p, n, cid) -> status: p is aligned; n points to a u64 at most 20. */
LOCAL_FUNCTION quic_cid_put
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    str     x3, [x2, #QUIC_CID_LENGTH]
    str     xzr, [x2, #QUIC_CID_ID]
    str     xzr, [x2, #(QUIC_CID_ID + 8)]
    str     xzr, [x2, #(QUIC_CID_ID + 16)]
    add     x2, x2, #QUIC_CID_ID
1:  cbz     x3, 2f
    ldrb    w4, [x0], #1
    strb    w4, [x2], #1
    sub     x3, x3, #1
    b       1b
2:  mov     x0, #0
    ret
END_FUNCTION quic_cid_put

/* Stage the validated wire extent in a dedicated aligned caller stack slot.
 * The count and output pointers already refer to independent extents.
 */
.set CID_PUT_LOCALS, 32
.macro CID_PUT_FROM_WIRE slot
    ldr     x9, [x1]
    add     x10, sp, #\slot
    cbz     x9, 91f
90:
    ldrb    w11, [x0], #1
    strb    w11, [x10], #1
    subs    x9, x9, #1
    b.ne    90b
91:
    add     x0, sp, #\slot
    bl      quic_cid_put
    stp     xzr, xzr, [sp, #\slot]
    str     xzr, [sp, #(\slot + 16)]
.endm

/* ---------------------------------------------------------------- Datagrams */

/*
 * quic_on_datagram(state, event, scratch, actions) -> status: each packet of the datagram in turn (RFC 9000
 * section 12.2): long headers until a short one, which takes the rest.
 * x20 position, x21 end, x22 the datagram size, x23 the event, x24 the
 * connection of the first packet (for the amplification count),
 * x25 the packet start, x19 the connection.
 */
.set DG_DCID, 0                         /* pointer */
.set DG_DCID_LEN, 8
.set DG_SCID, 16
.set DG_SCID_LEN, 24
.set DG_TYPE, 32
.set DG_VERSION, 40
.set DG_PN_OFF, 48
.set DG_END, 56
.set DG_TOKEN, 64
.set DG_TOKEN_LEN, 72
.set DG_WAS_BLOCKED, 80
.set DG_CONN_OFF, 88
.set DG_LOOKUP_CID, 96
.set DG_FRAME, 112
.macro FIND_DATAGRAM_CONNECTION
    /* Stage the eight-byte wire ID in an aligned core input buffer. */
    add     x1, sp, #DG_DCID_LEN
    add     x10, sp, #DG_LOOKUP_CID
    ldr     x9, [x1]
    cmp     x9, #8
    b.ne    98f
97: ldrb    w11, [x0], #1
    strb    w11, [x10], #1
    subs    x9, x9, #1
    b.ne    97b
98: add     x0, sp, #DG_LOOKUP_CID
    mov     x2, x27
    add     x3, sp, #DG_CONN_OFF
    bl      quic_conn_find
    ldr     x0, [sp, #DG_CONN_OFF]
    cbz     x0, 99f
    add     x0, x27, x0
99:
.endm

LOCAL_FUNCTION quic_on_datagram
    ENTER   VGET_FRAME + CID_PUT_LOCALS, DG_FRAME
    ldr     x9, [x2, #SC_SIZE]
    mov     x10, #QUIC_SCRATCH_SIZE
    cmp     x9, x10
    b.lo    62f
    mov     x27, x0
    mov     x23, x1
    mov     x28, x2
    str     x3, [x28, #SC_ACTIONS]
    str     xzr, [sp, #DG_WAS_BLOCKED]
    add     x20, x23, #QUIC_EV_DATA
    ldr     x22, [x23, #QUIC_EV_COUNT]
    add     x21, x20, x22
    mov     x24, #0
1:  cmp     x20, x21
    b.hs    9f
    mov     x25, x20
    ldrb    w9, [x20]
    tbz     w9, #7, 50f
    /* A long header: the version, the connection IDs. */
    sub     x10, x21, x20
    cmp     x10, #7
    b.lo    9f
    ldrb    w10, [x20, #1]
    ldrb    w11, [x20, #2]
    ldrb    w12, [x20, #3]
    ldrb    w13, [x20, #4]
    lsl     w10, w10, #24
    orr     w10, w10, w11, lsl #16
    orr     w10, w10, w12, lsl #8
    orr     w10, w10, w13
    str     x10, [sp, #DG_VERSION]
    ldrb    w11, [x20, #5]
    cmp     x11, #QUIC_CID_MAX
    b.hi    9f
    add     x12, x20, #6
    str     x12, [sp, #DG_DCID]
    str     x11, [sp, #DG_DCID_LEN]
    add     x12, x12, x11
    cmp     x12, x21
    b.hs    9f
    ldrb    w13, [x12], #1
    cmp     x13, #QUIC_CID_MAX
    b.hi    9f
    str     x12, [sp, #DG_SCID]
    str     x13, [sp, #DG_SCID_LEN]
    add     x12, x12, x13
    cmp     x12, x21
    b.hi    9f
    ldr     x10, [sp, #DG_VERSION]
    cbz     x10, 40f                        /* Version Negotiation */
    cmp     x10, #1
    b.ne    45f
    ubfx    x9, x9, #4, #2
    str     x9, [sp, #DG_TYPE]
    cmp     x9, #3
    b.eq    42f                             /* Retry */
    str     xzr, [sp, #DG_TOKEN_LEN]
    cbnz    x9, 2f
    mov     x0, x12                         /* Initial: the token */
    mov     x1, x21
    QUIC_VGET_WIRE (96 + DG_FRAME)
    cbz     x0, 9f
    sub     x10, x21, x0
    cmp     x1, x10
    b.hi    9f
    str     x0, [sp, #DG_TOKEN]
    str     x1, [sp, #DG_TOKEN_LEN]
    add     x12, x0, x1
2:  mov     x0, x12                         /* Length */
    mov     x1, x21
    QUIC_VGET_WIRE (96 + DG_FRAME)
    cbz     x0, 9f
    sub     x10, x21, x0
    cmp     x1, x10
    b.hi    9f
    str     x0, [sp, #DG_PN_OFF]
    add     x10, x0, x1
    str     x10, [sp, #DG_END]
    ldr     x9, [sp, #DG_TYPE]
    cmp     x9, #1
    b.eq    48f                             /* 0-RTT: dropped */
    /* The connection. */
    ldr     x0, [sp, #DG_DCID]
    FIND_DATAGRAM_CONNECTION
    cbnz    x0, 3f
    ldr     x9, [sp, #DG_TYPE]
    cbnz    x9, 48f
    /* The parsed wire extent has already been checked. */
    ldr     x9, [sp, #DG_DCID]
    ldr     x10, [sp, #DG_DCID_LEN]
    add     x0, sp, #(96 + DG_FRAME)
    str     x10, [x0]
    str     xzr, [x0, #8]
    str     xzr, [x0, #16]
    str     xzr, [x0, #24]
    add     x11, x0, #8
21: cbz     x10, 22f
    ldrb    w12, [x9], #1
    strb    w12, [x11], #1
    sub     x10, x10, #1
    b       21b
22:
    add     x1, x23, #QUIC_EV_SOCKET
    add     x2, x23, #QUIC_EV_ADDR
    mov     x3, x27
    mov     x9, #QUIC_CID_SIZE
    str     x9, [sp, #(96 + DG_FRAME + QUIC_CID_SIZE)]
    add     x4, sp, #(96 + DG_FRAME + QUIC_CID_SIZE)
    add     x5, sp, #DG_CONN_OFF
    bl      quic_conn_find_odcid
    cbnz    x0, 9f
    ldr     x0, [sp, #DG_CONN_OFF]
    cbz     x0, 20f
    add     x0, x27, x0
    b       3f
20:
    mov     x0, sp
    bl      quic_accept
    cbz     x0, 9f
3:  mov     x19, x0
    cbnz    x24, 31f
    mov     x24, x19
    /* Snapshot before packet processing can validate the credited connection. */
    ldr     x9, [x24, #C_ROLE]
    cbz     x9, 31f
    ldr     x9, [x24, #C_FLAGS]
    tbnz    x9, #5, 31f                    /* CF_VALIDATED */
    ldr     x9, [x24, #C_RX_BYTES]
    mov     x10, #3
    mul     x11, x9, x10
    umulh   x12, x9, x10
    ldr     x10, [x24, #C_TX_BYTES]
    adds    x10, x10, #MAX_DATAGRAM
    cset    x13, cs
    cmp     x11, x10
    sbcs    xzr, x12, x13
    cset    x9, cc
    str     x9, [sp, #DG_WAS_BLOCKED]
31: ldr     x9, [sp, #DG_TYPE]
    cmp     x9, #4
    b.eq    51f
    ldr     x9, [x19, #C_ROLE]              /* a client takes the server's connection ID from its first packet */
    cbnz    x9, 32f
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_GOT_PACKET
    b.ne    32f
    ldr     x9, [sp, #DG_TYPE]
    cmp     x9, #2
    b.hi    32f
    add     x2, x19, #C_RCID
    ldr     x0, [sp, #DG_SCID]
    add     x1, sp, #DG_SCID_LEN
    CID_PUT_FROM_WIRE (96 + DG_FRAME + VGET_FRAME)
    add     x2, x19, #C_ISCID
    ldr     x0, [sp, #DG_SCID]
    add     x1, sp, #DG_SCID_LEN
    CID_PUT_FROM_WIRE (96 + DG_FRAME + VGET_FRAME)
32: ldr     x9, [sp, #DG_TYPE]
    mov     x1, #SPACE_INITIAL
    cmp     x9, #2
    mov     x10, #SPACE_HANDSHAKE
    csel    x1, x10, x1, eq
    mov     x0, x19
    mov     x2, x25
    ldr     x3, [sp, #DG_PN_OFF]
    sub     x3, x3, x25
    ldr     x4, [sp, #DG_END]
    sub     x4, x4, x25
    bl      quic_packet_in
    ldr     x20, [sp, #DG_END]
    b       1b
    /* A short header: our connection ID of 8 bytes, then the rest of the datagram. */
50: sub     x10, x21, x20
    cmp     x10, #(1 + 8 + 20)
    b.lo    9f
    add     x0, x20, #1
    mov     x1, #8
    str     x1, [sp, #DG_DCID_LEN]
    FIND_DATAGRAM_CONNECTION
    cbz     x0, 9f
    mov     x9, #4                         /* internal dispatch value for a short header */
    str     x9, [sp, #DG_TYPE]
    b       3b
51: mov     x0, x19
    mov     x1, #SPACE_APP
    mov     x2, x20
    mov     x3, #9
    sub     x4, x21, x20
    bl      quic_packet_in
    b       9f
40: str     x12, [sp, #DG_END]               /* Version Negotiation: save the list across lookup */
    ldr     x0, [sp, #DG_DCID]
    FIND_DATAGRAM_CONNECTION
    cbz     x0, 9f
    mov     x1, x0
    ldr     x0, [sp, #DG_END]
    sub     x9, x21, x0
    and     x10, x0, #7
    stp     x9, x10, [sp, #DG_PN_OFF]
    and     x0, x0, #-8
    add     x2, sp, #DG_PN_OFF
    bl      quic_on_vn
    b       9f
42: ldr     x0, [sp, #DG_DCID]              /* Retry, for a client */
    FIND_DATAGRAM_CONNECTION
    cbz     x0, 9f
    mov     x19, x0
    mov     x0, x25
    sub     x1, x21, x25
    ldr     x2, [sp, #DG_SCID]
    ldr     x3, [sp, #DG_SCID_LEN]
    bl      quic_on_retry
    b       9f
45: ldr     x9, [x27, #(ST_CONFIG + QUIC_CFG_FLAGS)]   /* another version: Version Negotiation from a server */
    tst     x9, #QUIC_CFG_ACCEPT
    b.eq    9f
    cmp     x22, #1200
    b.lo    9f
    ldr     x0, [sp, #DG_DCID]
    FIND_DATAGRAM_CONNECTION
    cbnz    x0, 9f
    add     x0, sp, #DG_DCID
    bl      quic_send_vn
    b       9f
48: ldr     x20, [sp, #DG_END]              /* skip the packet */
    b       1b
9:  cbz     x24, 61f
    ldr     x9, [x24, #C_RX_BYTES]
    add     x9, x9, x22
    str     x9, [x24, #C_RX_BYTES]
    ldr     x10, [sp, #DG_WAS_BLOCKED]
    cbz     x10, 61f
    ldr     x10, [x24, #C_STATE]
    cmp     x10, #CS_CLOSING
    b.hs    61f
    ldr     x10, [x24, #C_FLAGS]
    tbnz    x10, #5, 60f                   /* CF_VALIDATED */
    mov     x10, #3
    mul     x11, x9, x10
    umulh   x12, x9, x10
    ldr     x10, [x24, #C_TX_BYTES]
    adds    x10, x10, #MAX_DATAGRAM
    cset    x13, cs
    cmp     x11, x10
    sbcs    xzr, x12, x13
    b.lo    61f
60: /* The normal same-step timer sweep owns expiry, including an overdue PTO. */
    mov     x0, x24
    add     x1, x27, #ST_NOW
    bl      quic_set_loss_timer
61: mov     x0, #QUIC_OK
    b       63f
62: mov     x0, #QUIC_BUFFER_TOO_SMALL
63: LEAVE   VGET_FRAME + CID_PUT_LOCALS, DG_FRAME
END_FUNCTION quic_on_datagram

/*
 * quic_accept(header) -> a new server connection for the first Initial of a
 * client, or 0: the server accepts, the datagram is at least 1200 bytes, the
 * Destination Connection ID is at least 8 bytes, and a slot is free.
 * header: the DG_* fields. x23 the event.
 */
LOCAL_FUNCTION quic_accept
    ENTER   COPY_LOCALS + CID_PUT_LOCALS
    mov     x20, x0
    ldr     x9, [x27, #(ST_CONFIG + QUIC_CFG_FLAGS)]
    tst     x9, #QUIC_CFG_ACCEPT
    b.eq    8f
    ldr     x9, [x23, #QUIC_EV_COUNT]
    cmp     x9, #1200
    b.lo    8f
    ldr     x9, [x20, #DG_DCID_LEN]
    cmp     x9, #8
    b.lo    8f
    mov     x9, #1
    str     x9, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #104
    bl      quic_conn_new
    ldr     x9, [sp, #104]
    cbz     x9, 8f
    add     x19, x27, x9
    ldr     x9, [x23, #QUIC_EV_SOCKET]
    str     x9, [x19, #C_SOCKET]
    add     x0, x19, #C_ADDR
    add     x1, x23, #QUIC_EV_ADDR
    mov     x2, #QUIC_ADDR_SIZE
    COPY_BYTES 0
    add     x2, x19, #C_ODCID
    ldr     x0, [x20, #DG_DCID]
    add     x1, x20, #DG_DCID_LEN
    CID_PUT_FROM_WIRE (96 + COPY_LOCALS)
    add     x2, x19, #C_RCID
    ldr     x0, [x20, #DG_SCID]
    add     x1, x20, #DG_SCID_LEN
    CID_PUT_FROM_WIRE (96 + COPY_LOCALS)
    add     x2, x19, #C_ISCID
    ldr     x0, [x20, #DG_SCID]
    add     x1, x20, #DG_SCID_LEN
    CID_PUT_FROM_WIRE (96 + COPY_LOCALS)
    add     x0, x19, #C_ODCID
    bl      quic_initial_install
    ldr     x9, [x19, #C_TLS]
    add     x9, x27, x9
    mov     x10, #TS_WAIT_CH
    str     x10, [x9, #T_STAGE]
    mov     x0, x19
    add     x1, x27, #ST_NOW
    add     x2, x27, #(ST_CONFIG + QUIC_CFG_KEEP_ALIVE)
    bl      quic_idle_reset
    mov     x0, x19
    b       9f
8:  mov     x0, #0
9:  LEAVE   COPY_LOCALS + CID_PUT_LOCALS
END_FUNCTION quic_accept

/*
 * quic_send_vn(header): a Version Negotiation packet back to a client that
 * offered another version (RFC 9000 section 6.1): the connection IDs swapped,
 * version 1 the only one listed. header: the DG_* fields. x23 the event.
 */
LOCAL_FUNCTION quic_send_vn
    ENTER   COPY_LOCALS + 32
    mov     x20, x0
    ldr     x9, [x20, #DG_DCID_LEN]
    ldr     x10, [x20, #DG_SCID_LEN]
    add     x21, x9, x10
    add     x21, x21, #11                   /* first byte, version, two lengths, one version */
    add     x1, x21, #(QUIC_ACT_DATA + 7)
    and     x1, x1, #~7
    mov     x0, #QUIC_ACTION_SEND
    APPEND_ACTION (96 + COPY_LOCALS), 9f
    mov     x22, x0
    ldr     x9, [x23, #QUIC_EV_SOCKET]
    str     x9, [x22, #QUIC_ACT_SOCKET]
    add     x0, x22, #QUIC_ACT_ADDR
    add     x1, x23, #QUIC_EV_ADDR
    mov     x2, #QUIC_ADDR_SIZE
    COPY_BYTES 0
    str     x21, [x22, #QUIC_ACT_COUNT]
    add     x24, x22, #QUIC_ACT_DATA
    mov     x0, x24
    mov     x1, #1
    bl      quic_random
    ldrb    w9, [x24]
    orr     w9, w9, #0x80
    strb    w9, [x24]
    str     wzr, [x24, #1]
    ldr     x2, [x20, #DG_SCID_LEN]
    strb    w2, [x24, #5]
    add     x0, x24, #6
    ldr     x1, [x20, #DG_SCID]
    COPY_BYTES 0
    ldr     x2, [x20, #DG_DCID_LEN]
    strb    w2, [x0], #1
    ldr     x1, [x20, #DG_DCID]
    COPY_BYTES 0
    strb    wzr, [x0]
    strb    wzr, [x0, #1]
    strb    wzr, [x0, #2]
    mov     w9, #1
    strb    w9, [x0, #3]
9:  LEAVE   COPY_LOCALS + 32
END_FUNCTION quic_send_vn

/*
 * quic_on_vn(datagram, conn, extent) -> status. The two extent words are
 * the list byte count and the byte offset from the aligned datagram slice.
 * Abandon an eligible dial when the complete list omits v1.
 */
LOCAL_FUNCTION quic_on_vn
    UNWIND_END_PROLOGUE
    ldr     x3, [x2, #8]
    add     x0, x0, x3
    ldr     x2, [x2]
    cbz     x2, 9f
    tst     x2, #3
    b.ne    9f
    ldr     x3, [x1, #C_ROLE]
    cbnz    x3, 9f
    ldr     x3, [x1, #C_STATE]
    cmp     x3, #CS_HANDSHAKE
    b.ne    9f
    ldr     x4, [x1, #C_FLAGS]
    tst     x4, #(CF_RETRIED | CF_GOT_PACKET)
    b.ne    9f
    mov     w5, #0x01000000
1:  ldr     w3, [x0]
    cmp     w3, w5
    b.eq    9f
    add     x0, x0, #4
    subs    x2, x2, #4
    b.ne    1b
    orr     x4, x4, #CF_GONE
    bic     x4, x4, #CF_CLOSE_FRAME
    str     x4, [x1, #C_FLAGS]
    mov     x3, #CS_DRAINING
    str     x3, [x1, #C_STATE]
    str     xzr, [x1, #C_ERROR]
    mov     x3, #QUIC_ERR_VERSION
    str     x3, [x1, #C_REASON]
    str     xzr, [x1, #C_PTO_COUNT]
    mov     x3, #-1
    str     x3, [x1, #C_LOSS_AT]
    str     xzr, [x1, #C_CLOSE_AT]
    str     x3, [x1, #C_PING_AT]
9:  mov     x0, #QUIC_OK
    ret
END_FUNCTION quic_on_vn

/*
 * quic_on_retry(packet, n, scid, scid_len): a Retry for a client before any
 * other packet of the server, once (RFC 9000 section 17.2.5): with a valid
 * integrity tag, the server's connection ID and the token are taken, the
 * Initial keys change, and the ClientHello goes again in new Initial packets.
 * x19 the connection.
 * x20 packet, x21 n, x22 scid, x23 scid length.
 */
.set RY_TAG, 0
.set RY_PLAIN, 16                       /* ByteList: empty */
.set RY_SEALED, 40                      /* ByteList: 24 + 16 */
.set RY_NONCE, 80
.set RY_EQUAL, 96
.set RY_WIRE, 112
.set RY_FRAME, 128
LOCAL_FUNCTION quic_on_retry
    ENTER   SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS + CID_PUT_LOCALS, RY_FRAME
    mov     x20, x0
    mov     x21, x1
    mov     x22, x2
    mov     x23, x3
    ldr     x9, [x19, #C_ROLE]
    cbnz    x9, 9f
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #(CF_GOT_PACKET | CF_RETRIED)
    b.ne    9f
    add     x9, x22, x23                    /* the token: after the SCID, up to the tag */
    add     x10, x20, x21
    sub     x10, x10, #16
    cmp     x9, x10
    b.hs    9f                              /* no token */
    sub     x9, x21, #16
    cmp     x9, #W_SEALED_MAX
    b.hi    9f
    /* The pseudo-packet in the packet buffer of the scratch: ODCID, then the Retry without its tag. */
    add     x24, x28, #SC_PKT_BUF
    sub     x25, x21, #16
    ldr     x2, [x19, #(C_ODCID + QUIC_CID_LENGTH)]
    add     x26, x25, x2
    add     x26, x26, #1
    BYTELIST x24, 0, 1776, x26
    strb    w2, [x24, #QUIC_BL_FIXED]
    add     x0, x24, #(QUIC_BL_FIXED + 1)
    add     x1, x19, #(C_ODCID + QUIC_CID_ID)
    COPY_BYTES SPACE_PTR_LOCALS, RY_FRAME
    mov     x1, x20
    mov     x2, x25
    COPY_BYTES SPACE_PTR_LOCALS, RY_FRAME
    mov     x10, #0
    BYTELIST sp, RY_PLAIN, 24, x10
    mov     x9, #40
    str     x9, [sp, #RY_SEALED]
    adr     x9, 508b                        /* the Retry nonce and key, in keys.s */
    ldr     x10, [x9]
    ldr     w11, [x9, #8]
    str     x10, [sp, #RY_NONCE]
    str     x11, [sp, #(RY_NONCE + 8)]
    adr     x0, 507b
    add     x1, sp, #RY_NONCE
    add     x2, sp, #RY_PLAIN
    mov     x3, x24
    add     x4, sp, #RY_SEALED
    CALL_GLOBAL crypto_aes128_gcm_ae
    add     x0, sp, #(RY_SEALED + 24)
    add     x1, x20, x25
    STAGE_EQUAL x1, 16, RY_WIRE
    EQUAL_BYTES 16, RY_EQUAL
    cbz     x0, 8f
    CLEAR_EQUAL 16, RY_WIRE
    CLEAR_EQUAL 16, (RY_SEALED + 24)
    /* Valid: the new connection ID, the token, new Initial keys. */
    ldr     x9, [x19, #C_FLAGS]
    orr     x9, x9, #CF_RETRIED
    str     x9, [x19, #C_FLAGS]
    str     x23, [sp, #RY_EQUAL]
    add     x2, x19, #C_RSCID
    mov     x0, x22
    add     x1, sp, #RY_EQUAL
    CID_PUT_FROM_WIRE (96 + RY_FRAME + SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS)
    add     x2, x19, #C_RCID
    mov     x0, x22
    add     x1, sp, #RY_EQUAL
    CID_PUT_FROM_WIRE (96 + RY_FRAME + SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS)
    add     x24, x22, x23                   /* the token */
    add     x25, x20, x21
    sub     x25, x25, #16
    sub     x25, x25, x24
    mov     x0, x25
    HEAP_ALLOC SPACE_PTR_LOCALS + COPY_LOCALS, RY_FRAME
    cbz     x0, 9f
    str     x0, [x19, #C_TOKEN]
    str     x25, [x19, #C_TOKEN_LEN]
    add     x0, x27, x0
    mov     x1, x24
    mov     x2, x25
    COPY_BYTES SPACE_PTR_LOCALS, RY_FRAME
    add     x0, x19, #C_RCID
    bl      quic_initial_install
    sub     x9, x19, x27                    /* retire the old Initial transmissions before resending */
    mov     x10, #SPACE_INITIAL
    str     x9, [sp, #(96 + RY_FRAME + QDS_CONN)]
    str     x10, [sp, #(96 + RY_FRAME + QDS_SPACE)]
    mov     x0, x27
    add     x1, sp, #(96 + RY_FRAME)
    bl      quic_drop_space_records
    mov     x1, #SPACE_INITIAL
    SPACE_PTR 0, RY_FRAME
    str     xzr, [x0, #SP_CTX_SENT]
    str     xzr, [x19, #C_PTO_COUNT]
    mov     x0, x19
    add     x1, x27, #ST_NOW
    bl      quic_set_loss_timer
    b       9f
8:
    CLEAR_EQUAL 16, RY_WIRE
    CLEAR_EQUAL 16, (RY_SEALED + 24)
9:  LEAVE   SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS + CID_PUT_LOCALS, RY_FRAME
END_FUNCTION quic_on_retry

/* ---------------------------------------------------------------- Packets */

/*
 * quic_packet_in(conn, space, packet, pn_offset, n): one packet of a
 * datagram: opened with the keys of its space (the next or the previous key
 * phase for a 1-RTT packet), checked, its packet number recorded, and its
 * frames handled. A packet that does not open is dropped; a 1-RTT one may be
 * a stateless reset.
 * x19 conn, x20 space, x21 packet, x22 pn offset, x23 n, x24 the space record.
 */
.set PK_WIRE, 16
.set PK_FRAME, 32
LOCAL_FUNCTION quic_packet_in
    ENTER   SPACE_PTR_LOCALS, PK_FRAME, 2
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x1, x20
    SPACE_PTR 0, PK_FRAME
    mov     x24, x0
    ldr     x9, [x19, #C_STATE]
    cmp     x9, #CS_DRAINING
    b.hs    9f
    ldr     x9, [x24, #SP_FLAGS]
    tst     x9, #SPF_RX
    b.eq    9f
    tst     x9, #SPF_DISCARDED
    b.ne    9f
    cmp     x23, #(W_HEADER_MAX + W_SEALED_MAX)
    b.hi    9f
    add     x0, x24, #SP_RX_KEYS
    bl      quic_try_open
    cbz     x0, 5f
    cmp     x20, #SPACE_APP                 /* 1-RTT: another key phase? */
    b.ne    4f
    ldrb    w9, [x28, #SC_PKT_BUF]
    ubfx    x9, x9, #2, #1
    ldr     x10, [x19, #C_KEY_PHASE]
    cmp     x9, x10
    b.eq    4f
    add     x0, x19, #C_NEXT_RX
    bl      quic_try_open
    cbnz    x0, 2f
    ldr     x9, [x28, #(SC_PKT_RESULT)]     /* the next phase must be newer than the current one */
    ldr     x10, [x19, #C_PHASE_PN]
    cmn     x10, #1
    b.eq    1f
    cmp     x9, x10
    b.ls    2f
1:  bl      quic_key_update                 /* the peer moved to the next key phase */
    mov     x0, x19
    add     x1, x27, #ST_NOW
    bl      quic_phase_start
    ldr     x9, [x28, #SC_PKT_RESULT]
    str     x9, [x19, #C_PHASE_PN]
    b       5f
2:  ldr     x9, [x19, #C_PREV_UNTIL]        /* a late packet of the previous phase */
    ldr     x10, [x27, #ST_NOW]
    cmn     x9, #1
    b.eq    4f
    cmp     x10, x9
    b.hs    4f
    add     x0, x19, #C_PREV_RX
    bl      quic_try_open
    cbz     x0, 5f
4:  cmp     x20, #SPACE_APP                 /* a stateless reset? (RFC 9000 section 10.3.1) */
    b.ne    9f
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_RESET_TOKEN
    b.eq    9f
    add     x0, x21, x23
    sub     x0, x0, #16
    add     x1, x19, #C_RCID_TOKEN
    STAGE_EQUAL x0, 16, PK_WIRE
    EQUAL_BYTES 16
    cbz     x0, 8f
    CLEAR_EQUAL 16, PK_WIRE
    mov     x9, #QUIC_ERR_RESET
    str     x9, [x19, #C_REASON]
    mov     x0, x19
    str     xzr, [sp, #0]
    add     x1, x27, #ST_NOW
    add     x2, sp, #0
    bl      quic_conn_drain
    b       9f
5:  /* Opened: the reserved bits, duplicates, then the frames. */
    ldrb    w9, [x28, #SC_PKT_BUF]
    mov     w10, #0x0C
    mov     w11, #0x18
    tst     w9, #0x80
    csel    w10, w10, w11, ne
    tst     w9, w10
    b.eq    6f
    mov     x0, #ERR_PROTOCOL
    mov     x9, #QUIC_ERR_PROTOCOL
    stp     x0, x9, [sp]
    mov     x0, x19
    add     x1, x27, #ST_NOW
    mov     x2, sp
    add     x3, sp, #8
    bl      quic_conn_close
    b       9f
6:  ldr     x9, [x19, #C_STATE]
    cmp     x9, #CS_CLOSING
    b.ne    61f
    ldr     x9, [x19, #C_FLAGS]             /* closing: answer with CONNECTION_CLOSE again */
    orr     x9, x9, #CF_CLOSE_FRAME
    str     x9, [x19, #C_FLAGS]
    b       9f
61: ldr     x22, [x28, #SC_PKT_RESULT]      /* the packet number */
    mov     x0, x24
    add     x1, x28, #SC_PKT_RESULT
    mov     x2, sp
    bl      quic_recv_pn
    cbnz    x0, 9f
    ldr     x9, [sp]
    cbnz    x9, 9f
    ldr     x9, [x24, #SP_LARGEST_RECV]
    cmn     x9, #1
    b.eq    7f
    cmp     x22, x9
    b.ls    71f
7:  str     x22, [x24, #SP_LARGEST_RECV]
    ldr     x9, [x27, #ST_NOW]
    str     x9, [x24, #SP_RECV_TIME]
71: ldr     x9, [x19, #C_FLAGS]
    orr     x9, x9, #CF_GOT_PACKET
    bic     x9, x9, #CF_ELICIT_SENT
    str     x9, [x19, #C_FLAGS]
    ldr     x9, [x28, #(SC_PKT_RESULT + 8)]
    add     x0, x28, #SC_PKT_BUF
    add     x0, x0, x9
    ldr     x1, [x28, #(SC_PKT_RESULT + 16)]
    mov     x2, x20
    bl      quic_frames
    cbz     x0, 72f
    cmn     x0, #1
    b.eq    9f                              /* CONNECTION_CLOSE: draining */
    mov     x9, #QUIC_ERR_PROTOCOL
    stp     x0, x9, [sp]
    mov     x0, x19
    add     x1, x27, #ST_NOW
    mov     x2, sp
    add     x3, sp, #8
    bl      quic_conn_close
    b       9f
72: tbz     x1, #0, 74f                     /* ack-eliciting: an ACK is due */
    ldr     x9, [x24, #SP_ACK_COUNT]
    add     x9, x9, #1
    str     x9, [x24, #SP_ACK_COUNT]
    cmp     x20, #SPACE_APP
    b.ne    73f
    cmp     x9, #2
    b.hs    73f
    ldr     x9, [x27, #ST_NOW]
    mov     x10, #25000                     /* our max_ack_delay */
    add     x9, x9, x10
    ldr     x10, [x24, #SP_ACK_AT]
    cmp     x9, x10
    csel    x10, x9, x10, lo
    str     x10, [x24, #SP_ACK_AT]
    b       74f
73: ldr     x9, [x24, #SP_FLAGS]
    orr     x9, x9, #SPF_ACK_NOW
    str     x9, [x24, #SP_FLAGS]
74: mov     x0, x19
    add     x1, x27, #ST_NOW
    add     x2, x27, #(ST_CONFIG + QUIC_CFG_KEEP_ALIVE)
    bl      quic_idle_reset
    ldr     x9, [x19, #C_ROLE]              /* a server: a Handshake packet validates the address and ends Initial */
    cbz     x9, 9f
    cmp     x20, #SPACE_HANDSHAKE
    b.ne    9f
    ldr     x9, [x19, #C_FLAGS]
    orr     x9, x9, #CF_VALIDATED
    str     x9, [x19, #C_FLAGS]
    INITIAL_REQUEST PK_FRAME
    bl      quic_discard_space
    b       9f
8:
    CLEAR_EQUAL 16, PK_WIRE
9:  LEAVE   SPACE_PTR_LOCALS, PK_FRAME, 2
END_FUNCTION quic_packet_in

/*
 * quic_try_open(keys) -> 0 when the packet at x21 (x23 bytes, the packet
 * number at x22) opens with the keys: it is copied to the packet buffer of the
 * scratch and opened there (quic_unprotect, then quic_open), the result in
 * SC_PKT_RESULT. Else the error; when quic_unprotect gave QUIC_OK, the buffer
 * then holds the packet without header protection.
 * x24 the space record.
 */
LOCAL_FUNCTION quic_try_open
    ENTER   COPY_LOCALS
    mov     x25, x0
    add     x0, x28, #SC_PKT_BUF
    mov     x1, x21
    mov     x2, x23
    COPY_BYTES 0
    mov     x0, x25
    add     x1, x28, #SC_PKT_BUF
    mov     x2, x22
    mov     x3, x23
    add     x4, x28, #SC_PKT_WORK
    bl      quic_unprotect
    cbnz    x0, 9f
    mov     x0, x25
    add     x1, x28, #SC_PKT_BUF
    mov     x2, x22
    mov     x3, x23
    ldr     x4, [x24, #SP_LARGEST_RECV]
    add     x5, x28, #SC_PKT_WORK
    add     x6, x28, #SC_PKT_RESULT
    bl      quic_open
9:  LEAVE   COPY_LOCALS
END_FUNCTION quic_try_open

/* ---------------------------------------------------------------- Frames */

.set V2_CALL_FRAME, 64
/* Adapt an unaligned frame cursor to the pair decoder's aligned inputs. */
.macro QUIC_V2_WIRE
    cmp     x0, x1
    b.hs    96f
    str     x0, [sp, #144]
    sub     x3, x1, x0
    cmp     x3, #16
    mov     x4, #16
    csel    x3, x3, x4, ls
    str     x3, [sp, #112]
    add     x4, sp, #96
    mov     x5, #0
97: ldrb    w6, [x0, x5]
    strb    w6, [x4, x5]
    add     x5, x5, #1
    cmp     x5, x3
    b.lo    97b
    mov     x0, x4
    add     x1, x4, #16
    add     x2, x4, #24
    bl      quic_v2
    cbnz    x0, 96f
    ldp     x0, x2, [sp, #136]
    add     x0, x0, x2
    b       98f
96: mov     x0, #0
98:
.endm

/*
 * quic_frames(p, n, space) -> x0 0, -1 after a CONNECTION_CLOSE, or the error
 * code; x1 bit 0 when the packet is ack-eliciting. The frames of a packet in
 * order (RFC 9000 section 19); Initial and Handshake packets carry PADDING,
 * PING, ACK, CRYPTO and CONNECTION_CLOSE only (section 12.4).
 * x19 the connection, x20 position, x21 end, x22 space, x23 ack-eliciting, x24 type.
 */
.set QFA_CALL, 96 + V2_CALL_FRAME
.set QFA_CALL_FRAME, ((QFA_SIZE + QFA_RESULT_SIZE + 15) & -16)

LOCAL_FUNCTION quic_frames
    ENTER   V2_CALL_FRAME + QFA_CALL_FRAME, 0, 2
    mov     x20, x0
    add     x21, x0, x1
    mov     x22, x2
    mov     x23, #0
    cbz     x1, 80f                         /* a packet with no frames */
1:  cmp     x20, x21
    b.hs    90f
    mov     x0, x20
    mov     x1, x21
    QUIC_VGET_WIRE (96)
    cbz     x0, 81f
    mov     x20, x0
    mov     x24, x1
    cmp     x24, #0x00
    b.eq    1b                              /* PADDING */
    cmp     x22, #SPACE_APP
    b.eq    2f
    cmp     x24, #0x03
    b.ls    2f
    cmp     x24, #0x06
    b.eq    2f
    cmp     x24, #0x1C
    b.eq    2f
    b       80f
2:  cmp     x24, #0x02
    b.eq    20f
    cmp     x24, #0x03
    b.eq    20f
    cmp     x24, #0x1C
    b.eq    28f
    cmp     x24, #0x1D
    b.eq    28f
    orr     x23, x23, #1                    /* every other frame is ack-eliciting */
    cmp     x24, #0x01
    b.eq    1b
    cmp     x24, #0x04
    b.eq    21f
    cmp     x24, #0x05
    b.eq    22f
    cmp     x24, #0x06
    b.eq    23f
    cmp     x24, #0x07
    b.eq    24f
    cmp     x24, #0x08
    b.lo    81f
    cmp     x24, #0x0F
    b.ls    25f
    cmp     x24, #0x10
    b.eq    30f
    cmp     x24, #0x11
    b.eq    31f
    cmp     x24, #0x12
    b.eq    32f
    cmp     x24, #0x14
    b.ls    33f
    cmp     x24, #0x15
    b.eq    34f
    cmp     x24, #0x16
    b.eq    33f
    cmp     x24, #0x17
    b.eq    33f
    cmp     x24, #0x18
    b.eq    25f
    cmp     x24, #0x19
    b.eq    33f
    cmp     x24, #0x1A
    b.eq    37f
    cmp     x24, #0x1B
    b.eq    38f
    cmp     x24, #0x1E
    b.eq    39f
    b       81f
20: add     x1, sp, #QFA_CALL               /* ACK */
    sub     x9, x19, x27
    stp     x9, x22, [x1, #QFA_CONN]
    add     x2, x28, #SC_PKT_BUF
    sub     x9, x20, x2
    sub     x10, x21, x2
    stp     x24, x9, [x1, #QFA_TYPE]
    str     x10, [x1, #QFA_END]
    mov     x0, x27
    add     x3, x28, #SC_ACK_WORK
    mov     x9, #SC_ACK_WORK_SIZE
    str     x9, [x3]
    add     x4, x1, #QFA_SIZE
    bl      quic_frame_ack
    ldp     x9, x1, [sp, #(QFA_CALL + QFA_SIZE)]
    cbnz    x1, 98f
    add     x20, x28, #SC_PKT_BUF
    add     x20, x20, x9
    b       1b
21: add     x0, x28, #SC_PKT_BUF             /* RESET_STREAM */
    sub     x9, x20, x0
    sub     x10, x21, x0
    stp     x9, x10, [sp, #96]
    add     x1, sp, #96
    add     x2, sp, #120
    bl      quic_v3
    cbnz    x0, 81f
    ldr     x9, [sp, #144]
    add     x20, x28, #SC_PKT_BUF
    add     x20, x20, x9
    sub     x9, x19, x27
    str     x9, [sp, #112]
    mov     x9, #1
    str     x9, [sp, #144]
    mov     x0, x27
    add     x1, sp, #112
    add     x2, sp, #96
    bl      quic_on_reset_stream
    ldr     x0, [sp, #96]
    b       61f
22: mov     x0, x20                         /* STOP_SENDING */
    mov     x1, x21
    QUIC_V2_WIRE
    cbz     x0, 81f
    mov     x20, x0
    sub     x9, x19, x27
    str     x9, [sp, #112]
    mov     x0, x27
    add     x1, sp, #112
    add     x2, sp, #96
    bl      quic_on_stop_sending
    ldr     x0, [sp, #96]
    b       61f
23: mov     x0, x20                         /* CRYPTO */
    mov     x1, x21
    QUIC_V2_WIRE
    cbz     x0, 81f
    ldr     x9, [sp, #128]
    sub     x10, x21, x0
    cmp     x9, x10
    b.hi    81f
    add     x20, x0, x9
    mov     x2, x0
    mov     x0, x22
    ldr     x1, [sp, #120]
    add     x10, x1, x9                     /* RFC 9000 section 19.6 */
    lsr     x10, x10, #62
    cbnz    x10, 81f
    mov     x3, x9
    bl      quic_on_crypto
    b       61f
24: ldr     x9, [x19, #C_ROLE]              /* NEW_TOKEN: for a client, not used */
    cbnz    x9, 80f
    mov     x0, x20
    mov     x1, x21
    QUIC_VGET_WIRE (96), 81f
    sub     x10, x21, x0
    cmp     x1, x10
    b.hi    81f
    cbz     x1, 81f
    add     x20, x0, x1
    b       1b
25: mov     x0, x27                         /* STREAM or NEW_CONNECTION_ID */
    add     x1, sp, #96
    add     x2, x28, #SC_PKT_BUF
    sub     x9, x19, x0
    sub     x10, x20, x2
    sub     x11, x21, x2
    stp     x9, x10, [x1]
    stp     x11, x24, [x1, #16]
    add     x3, x1, #32
    cmp     x24, #0x18
    b.ne    26f
    bl      quic_frame_new_cid
    b       27f
26: bl      quic_frame_stream
27: cbnz    x0, 81f
    ldp     x0, x9, [sp, #128]
    add     x20, x28, #SC_PKT_BUF
    add     x20, x20, x9
    b       61f
30: mov     x0, x20                         /* MAX_DATA */
    mov     x1, x21
    QUIC_VGET_WIRE (96), 81f
    mov     x20, x0
    ldr     x9, [x19, #C_TX_MAX]
    cmp     x1, x9
    csel    x9, x1, x9, hi
    str     x9, [x19, #C_TX_MAX]
    b       1b
31: mov     x0, x20                         /* MAX_STREAM_DATA */
    mov     x1, x21
    QUIC_V2_WIRE
    cbz     x0, 81f
    mov     x20, x0
    sub     x9, x19, x27
    str     x9, [sp, #112]
    mov     x0, x27
    add     x1, sp, #112
    add     x2, sp, #96
    bl      quic_on_max_stream_data
    ldr     x0, [sp, #96]
    b       61f
32: mov     x0, x20                         /* MAX_STREAMS (bidirectional) */
    mov     x1, x21
    QUIC_VGET_WIRE (96), 81f
    mov     x20, x0
    mov     x9, #1
    lsl     x9, x9, #60
    cmp     x1, x9
    b.hi    81f
    ldr     x9, [x19, #C_P_STREAMS]
    cmp     x1, x9
    b.ls    1b
    str     x1, [x19, #C_P_STREAMS]
    mov     x0, x27
    sub     x9, x19, x0
    str     x9, [sp, #96]
    add     x1, sp, #96
    bl      quic_assign_ids
    b       1b
33: mov     x0, x20                         /* MAX_STREAMS (uni), DATA_BLOCKED, STREAMS_BLOCKED, RETIRE_CONNECTION_ID: one varint */
    mov     x1, x21
    QUIC_VGET_WIRE (96), 81f
    mov     x20, x0
    b       36f
34: mov     x0, x20                         /* STREAM_DATA_BLOCKED: two varints */
    mov     x1, x21
    QUIC_V2_WIRE
    cbz     x0, 81f
    mov     x20, x0
    b       1b
37: sub     x9, x21, x20                    /* PATH_CHALLENGE */
    cmp     x9, #8
    b.lo    81f
    ldr     x9, [x20], #8
    str     x9, [x19, #C_CHALLENGE]
    ldr     x9, [x19, #C_FLAGS]
    orr     x9, x9, #CF_CHALLENGE
    str     x9, [x19, #C_FLAGS]
    b       1b
38: sub     x9, x21, x20                    /* PATH_RESPONSE: we send no challenge */
    cmp     x9, #8
    b.lo    81f
    add     x20, x20, #8
    b       1b
39: ldr     x9, [x19, #C_ROLE]              /* HANDSHAKE_DONE: for a client */
    cbnz    x9, 80f
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_CONFIRMED
    b.ne    1b
    CONNECTION_REQUEST
    bl      quic_confirm
    b       1b
36: cmp     x24, #0x19                      /* Only RETIRE_CONNECTION_ID checks the sequence. */
    b.ne    1b
    cbnz    x1, 80f
    b       1b
28: add     x0, x28, #SC_PKT_BUF            /* CONNECTION_CLOSE */
    add     x1, sp, #96
    ldr     x9, [sp, #128]                   /* start of the encoded type */
    add     x10, x9, #1
    cmp     x20, x10
    b.ne    80f
    cmp     x24, #0x1C
    csel    x9, x20, x9, eq
    sub     x9, x9, x0
    sub     x10, x21, x0
    stp     x9, x10, [x1]
    str     x24, [x1, #16]
    mov     x2, x19
    add     x3, x27, #ST_NOW
    bl      quic_frame_close
    cbnz    x0, 81f
    mov     x0, #-1
    b       99f
61: cbnz    x0, 97f                         /* x0 the error */
    b       1b
80: mov     x0, #ERR_PROTOCOL
    b       99f
81: mov     x0, #ERR_FRAME_ENCODING
    b       99f
90: mov     x0, #0
    b       99f
97: b       99f
98: mov     x0, x1
99: mov     x1, x23
    LEAVE   V2_CALL_FRAME + QFA_CALL_FRAME, 0, 2
END_FUNCTION quic_frames
.space 32  /* retain downstream function placement */

/* quic_v2(wire, available, out) -> status. Publish only after both reads. */
LOCAL_FUNCTION quic_v2
    ENTER   VGET_FRAME
    mov     x19, x0
    ldr     x20, [x1]
    add     x20, x19, x20                 /* one past the accessible wire extent */
    mov     x21, x2
    add     x2, sp, #112
    bl      quic_vget
    cbnz    x0, 9f
    ldp     x9, x22, [sp, #112]            /* first width and value */
    add     x0, x19, x9
    mov     x1, x20
    QUIC_VGET_WIRE (96)
    cbz     x0, 8f
    sub     x9, x0, x19
    stp     x22, x1, [x21]
    str     x9, [x21, #16]
    mov     x0, #0
    b       9f
8:  mov     x0, #2
9:  LEAVE   VGET_FRAME
END_FUNCTION quic_v2

/* quic_v3(packet, bounds, out) -> status. See docs/reference/packets.md#function-quic_v3. */
LOCAL_FUNCTION quic_v3
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    ldr     x1, [x1, #8]
    mov     x10, #3
1:  cmp     x9, x1
    b.hs    8f
    ldrb    w3, [x0, x9]
    lsr     x6, x3, #6
    mov     x4, #1
    lsl     x4, x4, x6
    sub     x5, x1, x9
    cmp     x5, x4
    b.lo    8f
    add     x4, x9, x4
    and     x6, x3, #0x3f
    add     x9, x9, #1
2:  cmp     x9, x4
    b.hs    3f
    ldrb    w3, [x0, x9]
    orr     x6, x3, x6, lsl #8
    add     x9, x9, #1
    b       2b
3:  str     x6, [x2]
    add     x2, x2, #8
    subs    x10, x10, #1
    b.ne    1b
    str     x9, [x2]
    mov     x0, #0
    ret
8:  mov     x0, #2
    ret
END_FUNCTION quic_v3
.space 144

/* quic_frame_ack(state, request, packet, scratch, result) -> status.
 * See docs/reference/packets.md#function-quic_frame_ack.
 */
.set QFA_OUT_SLOT, 96 + V2_CALL_FRAME + SPACE_PTR_LOCALS + QOA_SIZE
.set QFA_PACKET_SLOT, QFA_OUT_SLOT + 8
LOCAL_FUNCTION quic_frame_ack
    ENTER   V2_CALL_FRAME + SPACE_PTR_LOCALS + QOA_SIZE + 16
    mov     x27, x0
    mov     x28, x3
    ldp     x9, x22, [x1, #QFA_CONN]
    add     x19, x27, x9
    ldp     x9, x10, [x1, #QFA_TYPE]
    stp     x9, xzr, [x28, #(SC_FRAME + 32)]
    ldr     x11, [x1, #QFA_END]
    add     x21, x2, x11
    stp     x4, x2, [sp, #QFA_OUT_SLOT]
    add     x23, x28, #SC_ACK_RANGES
    mov     x0, x2
    add     x1, x1, #QFA_FIRST
    add     x2, x28, #SC_FRAME
    bl      quic_v3                         /* largest, delay, range count */
    cbnz    x0, 8f
    ldr     x20, [sp, #QFA_PACKET_SLOT]
    ldr     x9, [x28, #(SC_FRAME + 24)]
    add     x20, x20, x9
    /* The largest must be below the next packet number. */
    mov     x1, x22
    SPACE_PTR V2_CALL_FRAME
    ldr     x10, [x0, #SP_NEXT_PN]
    ldr     x9, [x28, #SC_FRAME]
    cmp     x9, x10
    b.hs    7f
    ldr     x24, [x28, #(SC_FRAME + 16)]
    ldr     x9, [x28, #(SC_FRAME + 8)]      /* the delay, in microseconds */
    ldr     x10, [x19, #C_P_ACK_EXP]
    lsl     x11, x9, x10
    lsr     x12, x11, x10
    cmp     x12, x9
    csinv   x9, x11, xzr, eq                /* saturate if the shift discarded bits */
    str     x9, [x28, #(SC_FRAME + 24)]
    mov     x0, x20                         /* the first range */
    mov     x1, x21
    QUIC_VGET_WIRE (96)
    cbz     x0, 8f
    mov     x20, x0
    ldr     x9, [x28, #SC_FRAME]
    cmp     x1, x9
    b.hi    6f
    sub     x25, x9, x1
    stp     x25, x9, [x23]
    mov     x26, #1
1:  cbz     x24, 3f
    mov     x0, x20
    mov     x1, x21
    QUIC_V2_WIRE
    cbz     x0, 8f
    mov     x20, x0
    ldp     x9, x10, [sp, #120]
    add     x11, x9, #2
    cmp     x11, x25
    b.hi    6f
    sub     x12, x25, x11                   /* the largest of this range */
    cmp     x10, x12
    b.hi    6f
    sub     x25, x12, x10
    cmp     x26, #SC_ACK_CAP
    b.hs    6f
    add     x13, x23, x26, lsl #4
    stp     x25, x12, [x13]
    add     x26, x26, #1
    sub     x24, x24, #1
    b       1b
3:  ldr     x9, [x28, #(SC_FRAME + 32)]
    cmp     x9, #0x03
    b.ne    4f
    ldr     x0, [sp, #QFA_PACKET_SLOT]      /* ECN counts */
    sub     x9, x20, x0
    sub     x10, x21, x0
    stp     x9, x10, [sp, #96]
    add     x1, sp, #96
    add     x2, sp, #112
    bl      quic_v3
    cbnz    x0, 8f
    ldr     x20, [sp, #QFA_PACKET_SLOT]
    ldr     x9, [sp, #136]
    add     x20, x20, x9
4:  add     x1, sp, #(96 + V2_CALL_FRAME + SPACE_PTR_LOCALS)
    sub     x9, x19, x27
    stp     x9, x22, [x1, #QOA_CONN]
    ldr     x10, [x28, #(SC_FRAME + 24)]
    stp     x26, x10, [x1, #QOA_COUNT]
    mov     x0, x27
    mov     x2, x23
    bl      quic_on_ack
    mov     x1, #0
    b       5f
6:  mov     x1, #ERR_FRAME_ENCODING
    b       5f
7:  mov     x1, #ERR_PROTOCOL
5:  ldr     x10, [sp, #QFA_PACKET_SLOT]
    sub     x9, x20, x10
    b       9f
8:  mov     x9, #0
    mov     x1, #ERR_FRAME_ENCODING
9:  ldr     x10, [sp, #QFA_OUT_SLOT]
    stp     x9, x1, [x10, #QFA_NEXT]
    mov     x0, #QUIC_OK
    LEAVE   V2_CALL_FRAME + SPACE_PTR_LOCALS + QOA_SIZE + 16
END_FUNCTION quic_frame_ack

/*
 * quic_frame_stream(state, request, packet, outcome) -> status.
 * Test type bits 8, 4 and 2 in turn for ID, OFF and LEN. Stage zero
 * for absent fields and check the body before entering the receiver.
 */
LOCAL_FUNCTION quic_frame_stream
    ENTER   16, 0, 1
    mov     x19, x0
    mov     x20, x2
    mov     x21, x3
    ldp     x8, x9, [x1]
    ldp     x1, x22, [x1, #16]
    str     x8, [sp, #64]
    mov     x0, x20
    add     x2, sp, #72
    mov     x10, #8
1:  mov     x6, #0
    tst     x22, x10
    b.eq    3f
    cmp     x9, x1
    b.hs    8f
    ldrb    w3, [x0, x9]
    lsr     x6, x3, #6
    mov     x4, #1
    lsl     x4, x4, x6
    sub     x5, x1, x9
    cmp     x5, x4
    b.lo    8f
    add     x4, x9, x4
    and     x6, x3, #0x3f
    add     x9, x9, #1
2:  cmp     x9, x4
    b.hs    3f
    ldrb    w3, [x0, x9]
    orr     x6, x3, x6, lsl #8
    add     x9, x9, #1
    b       2b
3:  str     x6, [x2]
    add     x2, x2, #8
    lsr     x10, x10, #1
    cmp     x10, #1
    b.ne    1b
    sub     x8, x1, x9
    ldr     x11, [sp, #88]
    cmp     x11, x8
    b.hi    8f
    tst     x22, #2
    csel    x11, x8, x11, eq
    str     x11, [sp, #88]
    add     x23, x9, x11
    and     x8, x9, #7
    and     x10, x22, #1
    stp     x8, x10, [sp, #96]
    and     x9, x9, #-8
    mov     x0, x19
    add     x1, sp, #64
    add     x2, x20, x9
    mov     x3, x21
    bl      quic_on_stream_frame
    str     x23, [x21, #8]
    b       9f
8:  mov     x0, #2
9:  LEAVE   16, 0, 1
END_FUNCTION quic_frame_stream
.space 240  /* retain downstream function placement */

/*
 * quic_frame_close(packet, bounds, conn, now) -> status
 * Decode error, frame type and length for transport close, or the already
 * identified type, error and length for application close. The reason must
 * fit before any connection update. The caller stops at this frame.
 */
LOCAL_FUNCTION quic_frame_close
    ENTER   0, 0, 1
    mov     x19, x2
    mov     x20, x3
    mov     x21, x1
    add     x2, sp, #64
    bl      quic_v3
    cbnz    x0, 9f
    ldr     x9, [x21, #8]
    ldr     x10, [sp, #88]
    sub     x9, x9, x10
    ldr     x10, [sp, #80]
    cmp     x9, x10
    b.lo    8f
    mov     x9, #QUIC_ERR_PEER
    str     x9, [x19, #C_REASON]
    mov     x0, x19
    mov     x1, x20
    add     x2, sp, #64
    ldr     x9, [x21, #16]
    cmp     x9, #0x1C
    b.eq    1f
    add     x2, sp, #72
1:  bl      quic_conn_drain
    b       9f
8:  mov     x0, #2
9:  LEAVE   0, 0, 1
END_FUNCTION quic_frame_close
.space 320  /* retain the placement of downstream linked functions */

/*
 * quic_frame_new_cid(state, request, packet, outcome) -> status.
 * The shared frame request supplies the connection offset and the bounded
 * packet cursor. Read the sequence number and retirement floor first.
 */
LOCAL_FUNCTION quic_frame_new_cid
    ENTER   16, 0, 1
    mov     x19, x0
    mov     x20, x2
    mov     x21, x3
    ldp     x8, x9, [x1]
    ldr     x1, [x1, #16]
    str     x8, [sp, #64]
    mov     x0, x20
    add     x2, sp, #72
    mov     x10, #16
1:  cmp     x9, x1
    b.hs    8f
    ldrb    w3, [x0, x9]
    lsr     x6, x3, #6
    mov     x4, #1
    lsl     x4, x4, x6
    sub     x5, x1, x9
    cmp     x5, x4
    b.lo    8f
    add     x4, x9, x4
    and     x6, x3, #0x3f
    add     x9, x9, #1
2:  cmp     x9, x4
    b.hs    3f
    ldrb    w3, [x0, x9]
    orr     x6, x3, x6, lsl #8
    add     x9, x9, #1
    b       2b
3:  str     x6, [x2]
    add     x2, x2, #8
    lsr     x10, x10, #1
    cmp     x10, #4
    b.ne    1b
    /* Check both integers, the CID extent and all 16 token bytes before any write. */
    ldr     x22, [sp, #72]
    ldr     x8, [sp, #64]
    add     x19, x19, x8
    cmp     x22, x6
    b.lo    8f
    cmp     x9, x1
    b.hs    8f
    ldrb    w3, [x20, x9]
    add     x9, x9, #1
    cbz     x3, 8f
    mov     x7, #QUIC_CID_MAX
    cmp     x7, x3
    b.lo    8f
    sub     x7, x1, x9
    add     x1, x3, #16
    cmp     x7, x1
    b.lo    8f
    add     x1, x1, x9
    add     x20, x20, x9
    ldr     x7, [x19, #C_RCID]
    cbz     x7, 70f
    ldr     x2, [x19, #C_RETIRE_SEQ]
    ldr     x7, [x19, #C_RETIRE_PRIOR]
    cmp     x6, x7
    b.hs    10f
    mov     x6, x7
10: ldr     x4, [x19, #C_RCID_SEQ]
    ldr     x5, [x19, #C_NCID_SEQ]
    cmp     x22, x6
    b.hs    11f
    /* An already retired sequence still needs a retirement frame. */
    cmn     x2, #1
    b.eq    12f
    cmp     x2, x22
    b.ne    71f
12: mov     x2, x22
    b       60f
11: cmp     x4, x6
    b.hs    20f
    /* Only one distinct unsent retirement fits in the connection. */
    cmp     x5, x6
    b.lo    71f
    cmn     x2, #1
    b.eq    13f
    cmp     x2, x4
    b.ne    71f
13: mov     x2, x4
    ldr     x7, [x19, #C_FLAGS]
    orr     x7, x7, #CF_RESET_TOKEN
    str     x7, [x19, #C_FLAGS]
    add     x8, x19, #C_RCID
    cmn     x5, #1
    b.eq    30f
    /* Promote the surviving spare, including its original reset token. */
    ldp     x7, x10, [x19, #(C_NCID + 0)]
    stp     x7, x10, [x8, #0]
    ldp     x7, x10, [x19, #(C_NCID + 16)]
    stp     x7, x10, [x8, #16]
    ldp     x7, x10, [x19, #(C_NCID + 32)]
    stp     x7, x10, [x8, #32]
    ldr     x7, [x19, #(C_NCID + 48)]
    str     x7, [x8, #48]
    cmp     x22, x5
    b.eq    21f
    b       22f
20: cmp     x5, x6
    b.hs    23f
    cmn     x2, #1
    b.eq    14f
    cmp     x2, x5
    b.ne    71f
14: mov     x2, x5
    cmp     x22, x4
    b.ne    22f
21: mov     x7, #NONE
    str     x7, [x19, #C_NCID_SEQ]
    b       60f
23: cmp     x22, x4
    b.eq    60f
    cmp     x22, x5
    b.eq    60f
    cmn     x5, #1
    b.eq    22f
    b       71f
22: add     x8, x19, #C_NCID
30:
    /* Install one padded connection ID, sequence number and token. */
    str     x3, [x8, #0]
    str     xzr, [x8, #8]
    str     xzr, [x8, #16]
    str     xzr, [x8, #24]
    str     x22, [x8, #32]
    add     x8, x8, #8
    mov     x9, #0
31: ldrb    w7, [x20, x9]
    strb    w7, [x8, x9]
    add     x9, x9, #1
    cmp     x9, x3
    b.lo    31b
    add     x20, x20, x3
    add     x8, x8, #32
    mov     x9, #0
    mov     x3, #16
32: ldrb    w7, [x20, x9]
    strb    w7, [x8, x9]
    add     x9, x9, #1
    cmp     x9, x3
    b.lo    32b
60: stp     x6, x2, [x19, #C_RETIRE_PRIOR]
    mov     x7, #0
    b       72f
70: mov     x7, #ERR_PROTOCOL
    b       72f
71: mov     x7, #ERR_CID_LIMIT
72: stp     x7, x1, [x21]
    mov     x0, #0
    b       9f
8:  mov     x0, #2
9:  LEAVE   16, 0, 1
END_FUNCTION quic_frame_new_cid

/*
 * quic_on_crypto(space, offset, data, len) -> 0 or the error code: CRYPTO
 * data joins the receive block of the space (at most 4 separate ranges, the
 * block CRYPTO_ROOM bytes), then TLS takes the messages that are complete.
 * x19 the connection, x20 the space record, x21 offset, x22 data, x23 len,
 * x24 the block, x25 space.
 */
LOCAL_FUNCTION quic_on_crypto
    ENTER   SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS
    mov     x25, x0
    mov     x21, x1
    mov     x22, x2
    mov     x23, x3
    mov     x1, x25
    SPACE_PTR 0
    mov     x20, x0
    ldr     x24, [x20, #SP_CRX]
    cbnz    x24, 1f
    mov     x0, #CRYPTO_ROOM
    HEAP_ALLOC SPACE_PTR_LOCALS + COPY_LOCALS
    cbz     x0, 7f
    mov     x24, x0
    str     x24, [x20, #SP_CRX]
    str     xzr, [x20, #SP_CRX_BASE]
    str     xzr, [x20, #SP_CRX_DONE]
    str     xzr, [x20, #SP_CRX_NR]
1:  ldr     x9, [x20, #SP_CRX_BASE]
    add     x10, x21, x23
    cmp     x10, x9
    b.ls    8f                              /* taken already */
    cmp     x21, x9
    b.hs    2f
    sub     x11, x9, x21
    add     x22, x22, x11
    sub     x23, x23, x11
    mov     x21, x9
2:  sub     x21, x21, x9                    /* block offsets */
    add     x26, x21, x23
    cmp     x26, #CRYPTO_ROOM
    b.hi    6f
    cbz     x23, 8f
    ldrb    w9, [x20, #SP_CRX_NR]           /* count is 0..4; a fifth separate range does not fit */
    tbz     w9, #2, 3f
    /* Borrow SPACE_PTR's dead locals and the first COPY_BYTES word. */
    add     x0, x20, #SP_CRX_NR
    stp     x21, x26, [sp, #96]
    add     x1, sp, #96
    add     x2, sp, #112
    bl      quic_crx_touches
    ldr     x9, [sp, #112]
    cbz     x9, 6f
3:  add     x0, x27, x24
    add     x0, x0, x21
    mov     x1, x22
    mov     x2, x23
    COPY_BYTES SPACE_PTR_LOCALS
    add     x0, x20, #SP_CRX_NR
    stp     x21, x26, [sp, #96]
    mov     x9, #4
    str     x9, [sp, #112]
    add     x1, sp, #96
    bl      quic_ranges_add
    mov     x0, x25
    bl      quic_tls_feed
    b       9f
6:  mov     x0, #ERR_CRYPTO_BUFFER
    b       9f
7:  mov     x0, #ERR_INTERNAL
    b       9f
8:  mov     x0, #0
9:  LEAVE   SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS
END_FUNCTION quic_on_crypto

/* quic_crx_touches(received, query, touches) -> status. A leaf. */
LOCAL_FUNCTION quic_crx_touches
    UNWIND_END_PROLOGUE
    ldr     x3, [x0], #8
    ldp     x4, x5, [x1]
    mov     x1, #0
1:  cbz     x3, 8f
    ldp     x6, x7, [x0], #16
    sub     x3, x3, #1
    cmp     x5, x6
    b.lo    1b
    cmp     x4, x7
    b.hi    1b
    mov     x1, #1
8:  str     x1, [x2]
    mov     x0, #0
    ret
END_FUNCTION quic_crx_touches

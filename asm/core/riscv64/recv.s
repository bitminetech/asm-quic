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
 * ConnectionId, for its role. s1 the connection.
 */
.set II_KEYS, 0                         /* InitialKeys, 96 bytes */
.set II_FRAME, 96
LOCAL_FUNCTION quic_initial_install
    ENTER   COPY_LOCALS, II_FRAME
    mv      a1, a0
    addi    a0, sp, (FL + II_KEYS)
    call    quic_initial_derive
    addi    s2, s1, C_SPACES                # the Initial space
    ld      t0, C_ROLE(s1)
    addi    s3, sp, (FL + II_KEYS + QUIC_INITIAL_CLIENT)
    addi    s4, sp, (FL + II_KEYS + QUIC_INITIAL_SERVER)
    mv      a1, s3                          # receive: the peer's keys
    bnez    t0, 1f
    mv      a1, s4
1:  addi    a0, s2, SP_RX_KEYS
    li      a2, QUIC_KEYS_SIZE
    COPY_BYTES 0, II_FRAME
    ld      t0, C_ROLE(s1)
    mv      a1, s4
    bnez    t0, 2f
    mv      a1, s3
2:  addi    a0, s2, SP_TX_KEYS
    li      a2, QUIC_KEYS_SIZE
    COPY_BYTES 0, II_FRAME
    ld      t0, SP_FLAGS(s2)
    ori     t0, t0, (SPF_RX | SPF_TX)
    sd      t0, SP_FLAGS(s2)
    LEAVE   COPY_LOCALS, II_FRAME
END_FUNCTION quic_initial_install

/* quic_cid_put(p, n, cid) -> status: p is aligned; n points to a u64 at most 20. */
LOCAL_FUNCTION quic_cid_put
    ld      a3, 0(a1)
    sd      a3, QUIC_CID_LENGTH(a2)
    sd      zero, QUIC_CID_ID(a2)
    sd      zero, (QUIC_CID_ID + 8)(a2)
    sd      zero, (QUIC_CID_ID + 16)(a2)
    addi    a2, a2, QUIC_CID_ID
1:  beqz    a3, 2f
    lbu     a5, 0(a0)
    sb      a5, 0(a2)
    addi    a0, a0, 1
    addi    a2, a2, 1
    addi    a3, a3, -1
    j       1b
2:  li      a0, 0
    ret
END_FUNCTION quic_cid_put

/* Stage the validated wire extent in a dedicated aligned caller stack slot.
 * The count and output pointers already refer to independent extents.
 */
.set CID_PUT_LOCALS, 32
.macro CID_PUT_FROM_WIRE slot
    ld      t0, 0(a1)
    addi    t1, sp, \slot
    beqz    t0, 91f
90:
    lbu     t2, 0(a0)
    sb      t2, 0(t1)
    addi    a0, a0, 1
    addi    t1, t1, 1
    addi    t0, t0, -1
    bnez    t0, 90b
91:
    addi    a0, sp, \slot
    call    quic_cid_put
    sd      zero, \slot(sp)
    sd      zero, (\slot + 8)(sp)
    sd      zero, (\slot + 16)(sp)
.endm

/* ---------------------------------------------------------------- Datagrams */

/*
 * quic_on_datagram(state, event, scratch, actions) -> status: each packet of the datagram in turn (RFC 9000
 * section 12.2): long headers until a short one, which takes the rest.
 * s2 position, s3 end, s4 the datagram size, s5 the event, s6 the
 * connection of the first packet (for the amplification count),
 * s7 the packet start, s1 the connection.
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
    addi    a1, sp, (FL + DG_DCID_LEN)
    addi    t1, sp, (FL + DG_LOOKUP_CID)
    ld      t0, 0(a1)
    li      t2, 8
    bne     t0, t2, 98f
97: lbu     t2, 0(a0)
    sb      t2, 0(t1)
    addi    a0, a0, 1
    addi    t1, t1, 1
    addi    t0, t0, -1
    bnez    t0, 97b
98: addi    a0, sp, (FL + DG_LOOKUP_CID)
    mv      a2, s9
    addi    a3, sp, (FL + DG_CONN_OFF)
    call    quic_conn_find
    ld      a0, (FL + DG_CONN_OFF)(sp)
    beqz    a0, 99f
    add     a0, s9, a0
99:
.endm

LOCAL_FUNCTION quic_on_datagram
    ENTER   VGET_FRAME + CID_PUT_LOCALS, DG_FRAME
    ld      t0, SC_SIZE(a2)
    li      t1, QUIC_SCRATCH_SIZE
    bltu    t0, t1, 62f
    mv      s9, a0
    mv      s5, a1
    mv      s10, a2
    sd      a3, SC_ACTIONS(s10)
    sd      zero, (FL + DG_WAS_BLOCKED)(sp)
    addi    s2, s5, QUIC_EV_DATA
    ld      s4, QUIC_EV_COUNT(s5)
    add     s3, s2, s4
    li      s6, 0
1:  bgeu    s2, s3, 9f
    mv      s7, s2
    lbu     t0, 0(s2)
    andi    t1, t0, 0x80
    beqz    t1, 50f
    /* A long header: the version, the connection IDs. */
    sub     t1, s3, s2
    li      t2, 7
    bltu    t1, t2, 9f
    lbu     t1, 1(s2)
    lbu     t2, 2(s2)
    lbu     t3, 3(s2)
    lbu     t4, 4(s2)
    slli    t1, t1, 24
    slli    t2, t2, 16
    or      t1, t1, t2
    slli    t3, t3, 8
    or      t1, t1, t3
    or      t1, t1, t4
    sd      t1, (FL + DG_VERSION)(sp)
    lbu     t2, 5(s2)
    li      t3, QUIC_CID_MAX
    bltu    t3, t2, 9f
    addi    t3, s2, 6
    sd      t3, (FL + DG_DCID)(sp)
    sd      t2, (FL + DG_DCID_LEN)(sp)
    add     t3, t3, t2
    bgeu    t3, s3, 9f
    lbu     t4, 0(t3)
    addi    t3, t3, 1
    li      t5, QUIC_CID_MAX
    bltu    t5, t4, 9f
    sd      t3, (FL + DG_SCID)(sp)
    sd      t4, (FL + DG_SCID_LEN)(sp)
    add     t3, t3, t4
    bltu    s3, t3, 9f
    ld      t1, (FL + DG_VERSION)(sp)
    beqz    t1, 40f                         # Version Negotiation
    li      t2, 1
    bne     t1, t2, 45f
    srli    t0, t0, 4
    andi    t0, t0, 3
    sd      t0, (FL + DG_TYPE)(sp)
    li      t2, 3
    beq     t0, t2, 42f                     # Retry
    sd      zero, (FL + DG_TOKEN_LEN)(sp)
    bnez    t0, 2f
    mv      a0, t3                          # Initial: the token
    mv      a1, s3
    QUIC_VGET_WIRE (FL + DG_FRAME)
    beqz    a0, 9f
    sub     t1, s3, a0
    bltu    t1, a1, 9f
    sd      a0, (FL + DG_TOKEN)(sp)
    sd      a1, (FL + DG_TOKEN_LEN)(sp)
    add     t3, a0, a1
2:  mv      a0, t3                          # Length
    mv      a1, s3
    QUIC_VGET_WIRE (FL + DG_FRAME)
    beqz    a0, 9f
    sub     t1, s3, a0
    bltu    t1, a1, 9f
    sd      a0, (FL + DG_PN_OFF)(sp)
    add     t1, a0, a1
    sd      t1, (FL + DG_END)(sp)
    ld      t0, (FL + DG_TYPE)(sp)
    li      t2, 1
    beq     t0, t2, 48f                     # 0-RTT: dropped
    /* The connection. */
    ld      a0, (FL + DG_DCID)(sp)
    FIND_DATAGRAM_CONNECTION
    bnez    a0, 3f
    ld      t0, (FL + DG_TYPE)(sp)
    bnez    t0, 48f
    /* The parsed wire extent has already been checked. */
    ld      t0, (FL + DG_DCID)(sp)
    ld      t1, (FL + DG_DCID_LEN)(sp)
    addi    a0, sp, (FL + DG_FRAME)
    sd      t1, 0(a0)
    sd      zero, 8(a0)
    sd      zero, 16(a0)
    sd      zero, 24(a0)
    addi    t2, a0, 8
21: beqz    t1, 22f
    lbu     a1, 0(t0)
    sb      a1, 0(t2)
    addi    t0, t0, 1
    addi    t2, t2, 1
    addi    t1, t1, -1
    j       21b
22:
    addi    a1, s5, QUIC_EV_SOCKET
    addi    a2, s5, QUIC_EV_ADDR
    mv      a3, s9
    li      t0, QUIC_CID_SIZE
    sd      t0, (FL + DG_FRAME + QUIC_CID_SIZE)(sp)
    addi    a4, sp, (FL + DG_FRAME + QUIC_CID_SIZE)
    addi    a5, sp, (FL + DG_CONN_OFF)
    call    quic_conn_find_odcid
    bnez    a0, 9f
    ld      a0, (FL + DG_CONN_OFF)(sp)
    beqz    a0, 20f
    add     a0, s9, a0
    j       3f
20:
    addi    a0, sp, (FL + DG_DCID)
    call    quic_accept
    beqz    a0, 9f
3:  mv      s1, a0
    bnez    s6, 31f
    mv      s6, s1
    /* Snapshot before packet processing can validate the credited connection. */
    ld      t0, C_ROLE(s6)
    beqz    t0, 31f
    ld      t0, C_FLAGS(s6)
    andi    t0, t0, CF_VALIDATED
    bnez    t0, 31f
    LDX     t0, s6, C_RX_BYTES
    li      t1, 3
    mulhu   t2, t0, t1
    mul     t3, t0, t1
    LDX     t0, s6, C_TX_BYTES
    li      t1, MAX_DATAGRAM
    add     t4, t0, t1
    sltu    t5, t4, t0
    bltu    t5, t2, 31f
    bltu    t2, t5, 30f
    bgeu    t3, t4, 31f
30: li      t0, 1
    sd      t0, (FL + DG_WAS_BLOCKED)(sp)
31: ld      t0, (FL + DG_TYPE)(sp)
    li      t1, 4
    beq     t0, t1, 51f
    ld      t0, C_ROLE(s1)                  # a client takes the server's connection ID from its first packet
    bnez    t0, 32f
    ld      t0, C_FLAGS(s1)
    ANDV    t0, CF_GOT_PACKET
    bnez    t0, 32f
    ld      t0, (FL + DG_TYPE)(sp)
    li      t1, 2
    bltu    t1, t0, 32f
    addi    a2, s1, C_RCID
    ld      a0, (FL + DG_SCID)(sp)
    addi    a1, sp, (FL + DG_SCID_LEN)
    CID_PUT_FROM_WIRE (FL + DG_FRAME + VGET_FRAME)
    addi    a2, s1, C_ISCID
    ld      a0, (FL + DG_SCID)(sp)
    addi    a1, sp, (FL + DG_SCID_LEN)
    CID_PUT_FROM_WIRE (FL + DG_FRAME + VGET_FRAME)
32: ld      t0, (FL + DG_TYPE)(sp)
    li      a1, SPACE_INITIAL
    li      t1, 2
    bne     t0, t1, 33f
    li      a1, SPACE_HANDSHAKE
33: mv      a0, s1
    mv      a2, s7
    ld      a3, (FL + DG_PN_OFF)(sp)
    sub     a3, a3, s7
    ld      a4, (FL + DG_END)(sp)
    sub     a4, a4, s7
    call    quic_packet_in
    ld      s2, (FL + DG_END)(sp)
    j       1b
    /* A short header: our connection ID of 8 bytes, then the rest of the datagram. */
50: sub     t1, s3, s2
    li      t2, (1 + 8 + 20)
    bltu    t1, t2, 9f
    addi    a0, s2, 1
    li      a1, 8
    sd      a1, (FL + DG_DCID_LEN)(sp)
    FIND_DATAGRAM_CONNECTION
    beqz    a0, 9f
    li      t0, 4                         # internal dispatch value for a short header
    sd      t0, (FL + DG_TYPE)(sp)
    j       3b
51: mv      a0, s1
    li      a1, SPACE_APP
    mv      a2, s2
    li      a3, 9
    sub     a4, s3, s2
    call    quic_packet_in
    j       9f
40: sd      t3, (FL + DG_END)(sp)           # Version Negotiation: save the list across lookup
    ld      a0, (FL + DG_DCID)(sp)
    FIND_DATAGRAM_CONNECTION
    beqz    a0, 9f
    mv      a1, a0
    ld      a0, (FL + DG_END)(sp)
    sub     t0, s3, a0
    sd      t0, (FL + DG_PN_OFF)(sp)
    andi    t1, a0, 7
    sd      t1, (FL + DG_END)(sp)
    andi    a0, a0, -8
    addi    a2, sp, (FL + DG_PN_OFF)
    call    quic_on_vn
    j       9f
42: ld      a0, (FL + DG_DCID)(sp)          # Retry, for a client
    FIND_DATAGRAM_CONNECTION
    beqz    a0, 9f
    mv      s1, a0
    mv      a0, s7
    sub     a1, s3, s7
    ld      a2, (FL + DG_SCID)(sp)
    ld      a3, (FL + DG_SCID_LEN)(sp)
    call    quic_on_retry
    j       9f
45: CFG     t0, QUIC_CFG_FLAGS              # another version: Version Negotiation from a server
    andi    t0, t0, QUIC_CFG_ACCEPT
    beqz    t0, 9f
    li      t1, 1200
    bltu    s4, t1, 9f
    ld      a0, (FL + DG_DCID)(sp)
    FIND_DATAGRAM_CONNECTION
    bnez    a0, 9f
    addi    a0, sp, (FL + DG_DCID)
    call    quic_send_vn
    j       9f
48: ld      s2, (FL + DG_END)(sp)           # skip the packet
    j       1b
9:  beqz    s6, 61f
    LDX     t0, s6, C_RX_BYTES
    add     t0, t0, s4
    SDX     t0, s6, C_RX_BYTES
    ld      t1, (FL + DG_WAS_BLOCKED)(sp)
    beqz    t1, 61f
    ld      t1, C_STATE(s6)
    li      t2, CS_CLOSING
    bgeu    t1, t2, 61f
    ld      t1, C_FLAGS(s6)
    andi    t1, t1, CF_VALIDATED
    bnez    t1, 60f
    li      t1, 3
    mulhu   t2, t0, t1
    mul     t3, t0, t1
    LDX     t0, s6, C_TX_BYTES
    li      t1, MAX_DATAGRAM
    add     t4, t0, t1
    sltu    t5, t4, t0
    bltu    t5, t2, 60f
    bltu    t2, t5, 61f
    bltu    t3, t4, 61f
60: /* The normal same-step timer sweep owns expiry, including an overdue PTO. */
    mv      a0, s6
    addi    a1, s9, ST_NOW
    call    quic_set_loss_timer
61: li      a0, QUIC_OK
    j       63f
62: li      a0, QUIC_BUFFER_TOO_SMALL
63: LEAVE   VGET_FRAME + CID_PUT_LOCALS, DG_FRAME
END_FUNCTION quic_on_datagram

/*
 * quic_accept(header) -> a new server connection for the first Initial of a
 * client, or 0: the server accepts, the datagram is at least 1200 bytes, the
 * Destination Connection ID is at least 8 bytes, and a slot is free.
 * header: the DG_* fields. s5 the event.
 */
LOCAL_FUNCTION quic_accept
    ENTER   COPY_LOCALS + CID_PUT_LOCALS
    mv      s2, a0
    CFG     t0, QUIC_CFG_FLAGS
    andi    t0, t0, QUIC_CFG_ACCEPT
    beqz    t0, 8f
    ld      t0, QUIC_EV_COUNT(s5)
    li      t1, 1200
    bltu    t0, t1, 8f
    ld      t0, DG_DCID_LEN(s2)
    li      t1, 8
    bltu    t0, t1, 8f
    li      t0, 1
    sd      t0, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_conn_new
    ld      a0, (FL + 8)(sp)
    beqz    a0, 8f
    add     s1, s9, a0
    ld      t0, QUIC_EV_SOCKET(s5)
    sd      t0, C_SOCKET(s1)
    addi    a0, s1, C_ADDR
    addi    a1, s5, QUIC_EV_ADDR
    li      a2, QUIC_ADDR_SIZE
    COPY_BYTES 0
    addi    a2, s1, C_ODCID
    ld      a0, DG_DCID(s2)
    addi    a1, s2, DG_DCID_LEN
    CID_PUT_FROM_WIRE (FL + COPY_LOCALS)
    addi    a2, s1, C_RCID
    ld      a0, DG_SCID(s2)
    addi    a1, s2, DG_SCID_LEN
    CID_PUT_FROM_WIRE (FL + COPY_LOCALS)
    addi    a2, s1, C_ISCID
    ld      a0, DG_SCID(s2)
    addi    a1, s2, DG_SCID_LEN
    CID_PUT_FROM_WIRE (FL + COPY_LOCALS)
    addi    a0, s1, C_ODCID
    call    quic_initial_install
    LDX     t0, s1, C_TLS
    add     t0, s9, t0
    li      t1, TS_WAIT_CH
    sd      t1, T_STAGE(t0)
    mv      a0, s1
    addi    a1, s9, ST_NOW
    addi    a2, s9, (ST_CONFIG + QUIC_CFG_KEEP_ALIVE)
    call    quic_idle_reset
    mv      a0, s1
    j       9f
8:  li      a0, 0
9:  LEAVE   COPY_LOCALS + CID_PUT_LOCALS
END_FUNCTION quic_accept

/*
 * quic_send_vn(header): a Version Negotiation packet back to a client that
 * offered another version (RFC 9000 section 6.1): the connection IDs swapped,
 * version 1 the only one listed. header: the DG_* fields. s5 the event.
 */
LOCAL_FUNCTION quic_send_vn
    ENTER   COPY_LOCALS + 32
    mv      s2, a0
    ld      t0, DG_DCID_LEN(s2)
    ld      t1, DG_SCID_LEN(s2)
    add     s3, t0, t1
    addi    s3, s3, 11                      # first byte, version, two lengths, one version
    addi    a1, s3, (QUIC_ACT_DATA + 7)
    andi    a1, a1, -8
    li      a0, QUIC_ACTION_SEND
    APPEND_ACTION (FL + COPY_LOCALS), 9f
    mv      s4, a0
    ld      t0, QUIC_EV_SOCKET(s5)
    sd      t0, QUIC_ACT_SOCKET(s4)
    addi    a0, s4, QUIC_ACT_ADDR
    addi    a1, s5, QUIC_EV_ADDR
    li      a2, QUIC_ADDR_SIZE
    COPY_BYTES 0
    sd      s3, QUIC_ACT_COUNT(s4)
    addi    s6, s4, QUIC_ACT_DATA
    mv      a0, s6
    li      a1, 1
    call    quic_random
    lbu     t0, 0(s6)
    ori     t0, t0, 0x80
    sb      t0, 0(s6)
    sb      zero, 1(s6)
    sb      zero, 2(s6)
    sb      zero, 3(s6)
    sb      zero, 4(s6)
    ld      a2, DG_SCID_LEN(s2)
    sb      a2, 5(s6)
    addi    a0, s6, 6
    ld      a1, DG_SCID(s2)
    COPY_BYTES 0
    ld      a2, DG_DCID_LEN(s2)
    sb      a2, 0(a0)
    addi    a0, a0, 1
    ld      a1, DG_DCID(s2)
    COPY_BYTES 0
    sb      zero, 0(a0)
    sb      zero, 1(a0)
    sb      zero, 2(a0)
    li      t0, 1
    sb      t0, 3(a0)
9:  LEAVE   COPY_LOCALS + 32
END_FUNCTION quic_send_vn

/*
 * quic_on_vn(datagram, conn, extent) -> status. The two extent words are
 * the list byte count and the byte offset from the aligned datagram slice.
 * Abandon an eligible dial when the complete list omits v1.
 */
LOCAL_FUNCTION quic_on_vn
    UNWIND_END_PROLOGUE
    ld      t0, 8(a2)
    /* Keep the scan entry four-byte aligned for the RV64 fetch granules. */
    .option push
    .option norvc
    add     a0, a0, t0
    .option pop
    ld      a2, 0(a2)
    beqz    a2, 9f
    andi    t0, a2, 3
    bnez    t0, 9f
    ld      t0, C_ROLE(a1)
    bnez    t0, 9f
    ld      t0, C_STATE(a1)
    li      t1, CS_HANDSHAKE
    bne     t0, t1, 9f
    ld      a3, C_FLAGS(a1)
    srli    t0, a3, 11
    andi    t0, t0, 3
    bnez    t0, 9f
1:  lbu     t0, 0(a0)
    lbu     t1, 1(a0)
    lbu     t2, 2(a0)
    lbu     a4, 3(a0)
    or      t0, t0, t1
    or      t0, t0, t2
    addi    a4, a4, -1
    or      t0, t0, a4
    beqz    t0, 9f
    addi    a0, a0, 4
    addi    a2, a2, -4
    bnez    a2, 1b
    ori     a3, a3, CF_GONE
    andi    a3, a3, -513
    sd      a3, C_FLAGS(a1)
    li      t0, CS_DRAINING
    sd      t0, C_STATE(a1)
    sd      zero, C_ERROR(a1)
    li      t0, QUIC_ERR_VERSION
    sd      t0, C_REASON(a1)
    addi    a1, a1, 2040
    sd      zero, (C_PTO_COUNT - 2040)(a1)
    li      t0, -1
    sd      t0, (C_LOSS_AT - 2040)(a1)
    sd      zero, (C_CLOSE_AT - 2040)(a1)
    sd      t0, (C_PING_AT - 2040)(a1)
9:  li      a0, QUIC_OK
    ret
END_FUNCTION quic_on_vn

/*
 * quic_on_retry(packet, n, scid, scid_len): a Retry for a client before any
 * other packet of the server, once (RFC 9000 section 17.2.5): with a valid
 * integrity tag, the server's connection ID and the token are taken, the
 * Initial keys change, and the ClientHello goes again in new Initial packets.
 * s1 the connection.
 * s2 packet, s3 n, s4 scid, s5 scid length.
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
    mv      s2, a0
    mv      s3, a1
    mv      s4, a2
    mv      s5, a3
    ld      t0, C_ROLE(s1)
    bnez    t0, 9f
    ld      t0, C_FLAGS(s1)
    ANDV    t0, (CF_GOT_PACKET | CF_RETRIED)
    bnez    t0, 9f
    add     t0, s4, s5                      # the token: after the SCID, up to the tag
    add     t1, s2, s3
    addi    t1, t1, -16
    bgeu    t0, t1, 9f                      # no token
    addi    t0, s3, -16
    li      t1, W_SEALED_MAX
    bltu    t1, t0, 9f
    /* The pseudo-packet in the packet buffer of the scratch: ODCID, then the Retry without its tag. */
    addi    s6, s10, SC_PKT_BUF
    addi    s7, s3, -16
    ld      a2, (C_ODCID + QUIC_CID_LENGTH)(s1)
    add     s8, s7, a2
    addi    s8, s8, 1
    BYTELIST s6, 0, 1776, s8
    sb      a2, QUIC_BL_FIXED(s6)
    addi    a0, s6, (QUIC_BL_FIXED + 1)
    addi    a1, s1, (C_ODCID + QUIC_CID_ID)
    COPY_BYTES SPACE_PTR_LOCALS, RY_FRAME
    mv      a1, s2
    mv      a2, s7
    COPY_BYTES SPACE_PTR_LOCALS, RY_FRAME
    li      t1, 0
    BYTELIST sp, (FL + RY_PLAIN), 24, t1
    li      t0, 40
    sd      t0, (FL + RY_SEALED)(sp)
    sd      zero, (FL + RY_NONCE + 8)(sp)
    addi    a0, sp, (FL + RY_NONCE)
    lla     a1, 508b                        # the Retry nonce and key, in keys.s
    li      a2, 12
    COPY_BYTES SPACE_PTR_LOCALS, RY_FRAME
    lla     a0, 507b
    addi    a1, sp, (FL + RY_NONCE)
    addi    a2, sp, (FL + RY_PLAIN)
    mv      a3, s6
    addi    a4, sp, (FL + RY_SEALED)
    CALL_GLOBAL crypto_aes128_gcm_ae
    addi    a0, sp, (FL + RY_SEALED + 24)
    add     a1, s2, s7
    STAGE_EQUAL a1, 16, RY_WIRE
    EQUAL_BYTES 16, RY_EQUAL
    beqz    a0, 8f
    CLEAR_EQUAL 16, RY_WIRE
    CLEAR_EQUAL 16, (RY_SEALED + 24)
    /* Valid: the new connection ID, the token, new Initial keys. */
    ld      t0, C_FLAGS(s1)
    ORV     t0, CF_RETRIED
    sd      t0, C_FLAGS(s1)
    sd      s5, (FL + RY_EQUAL)(sp)
    addi    a2, s1, C_RSCID
    mv      a0, s4
    addi    a1, sp, (FL + RY_EQUAL)
    CID_PUT_FROM_WIRE (FL + RY_FRAME + SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS)
    addi    a2, s1, C_RCID
    mv      a0, s4
    addi    a1, sp, (FL + RY_EQUAL)
    CID_PUT_FROM_WIRE (FL + RY_FRAME + SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS)
    add     s6, s4, s5                      # the token
    add     s7, s2, s3
    addi    s7, s7, -16
    sub     s7, s7, s6
    mv      a0, s7
    HEAP_ALLOC SPACE_PTR_LOCALS + COPY_LOCALS, RY_FRAME
    beqz    a0, 9f
    sd      a0, C_TOKEN(s1)
    sd      s7, C_TOKEN_LEN(s1)
    add     a0, s9, a0
    mv      a1, s6
    mv      a2, s7
    COPY_BYTES SPACE_PTR_LOCALS, RY_FRAME
    addi    a0, s1, C_RCID
    call    quic_initial_install
    sub     t0, s1, s9                      # retire the old Initial transmissions before resending
    li      t1, SPACE_INITIAL
    sd      t0, (FL + RY_FRAME + QDS_CONN)(sp)
    sd      t1, (FL + RY_FRAME + QDS_SPACE)(sp)
    mv      a0, s9
    addi    a1, sp, (FL + RY_FRAME)
    call    quic_drop_space_records
    li      a1, SPACE_INITIAL
    SPACE_PTR 0, RY_FRAME
    sd      zero, SP_CTX_SENT(a0)
    SDX     zero, s1, C_PTO_COUNT
    mv      a0, s1
    addi    a1, s9, ST_NOW
    call    quic_set_loss_timer
    j       9f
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
 * s1 conn, s2 space, s3 packet, s4 pn offset, s5 n, s6 the space record.
 */
.set PK_WIRE, 16
.set PK_FRAME, 32
LOCAL_FUNCTION quic_packet_in
    ENTER   SPACE_PTR_LOCALS, PK_FRAME
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      a1, s2
    SPACE_PTR 0, PK_FRAME
    mv      s6, a0
    ld      t0, C_STATE(s1)
    li      t1, CS_DRAINING
    bgeu    t0, t1, 9f
    ld      t0, SP_FLAGS(s6)
    andi    t1, t0, SPF_RX
    beqz    t1, 9f
    andi    t1, t0, SPF_DISCARDED
    bnez    t1, 9f
    li      t0, (W_HEADER_MAX + W_SEALED_MAX)
    bltu    t0, s5, 9f
    addi    a0, s6, SP_RX_KEYS
    call    quic_try_open
    beqz    a0, 5f
    li      t0, SPACE_APP                   # 1-RTT: another key phase?
    bne     s2, t0, 4f
    lbu     t0, SC_PKT_BUF(s10)
    srli    t0, t0, 2
    andi    t0, t0, 1
    LDX     t1, s1, C_KEY_PHASE
    beq     t0, t1, 4f
    ADDX    a0, s1, C_NEXT_RX
    call    quic_try_open
    bnez    a0, 2f
    ld      t0, SC_PKT_RESULT(s10)          # the next phase must be newer than the current one
    LDX     t1, s1, C_PHASE_PN
    li      t2, -1
    beq     t1, t2, 1f
    bgeu    t1, t0, 2f
1:  call    quic_key_update                 # the peer moved to the next key phase
    mv      a0, s1
    addi    a1, s9, ST_NOW
    call    quic_phase_start
    ld      t0, SC_PKT_RESULT(s10)
    SDX     t0, s1, C_PHASE_PN
    j       5f
2:  LDX     t0, s1, C_PREV_UNTIL            # a late packet of the previous phase
    ld      t1, ST_NOW(s9)
    li      t2, -1
    beq     t0, t2, 4f
    bgeu    t1, t0, 4f
    ADDX    a0, s1, C_PREV_RX
    call    quic_try_open
    beqz    a0, 5f
4:  li      t0, SPACE_APP                   # a stateless reset? (RFC 9000 section 10.3.1)
    bne     s2, t0, 9f
    ld      t0, C_FLAGS(s1)
    ANDV    t0, CF_RESET_TOKEN
    beqz    t0, 9f
    add     a0, s3, s5
    addi    a0, a0, -16
    addi    a1, s1, C_RCID_TOKEN
    STAGE_EQUAL a0, 16, PK_WIRE
    EQUAL_BYTES 16
    beqz    a0, 8f
    CLEAR_EQUAL 16, PK_WIRE
    li      t0, QUIC_ERR_RESET
    sd      t0, C_REASON(s1)
    mv      a0, s1
    sd      zero, FL(sp)
    addi    a1, s9, ST_NOW
    addi    a2, sp, FL
    call    quic_conn_drain
    j       9f
5:  /* Opened: the reserved bits, duplicates, then the frames. */
    lbu     t0, SC_PKT_BUF(s10)
    li      t1, 0x18
    andi    t2, t0, 0x80
    beqz    t2, 51f
    li      t1, 0x0C
51: and     t0, t0, t1
    beqz    t0, 6f
    li      a0, ERR_PROTOCOL
    sd      a0, FL(sp)
    li      t0, QUIC_ERR_PROTOCOL
    sd      t0, (FL + 8)(sp)
    mv      a0, s1
    addi    a1, s9, ST_NOW
    addi    a2, sp, FL
    addi    a3, sp, (FL + 8)
    call    quic_conn_close
    j       9f
6:  ld      t0, C_STATE(s1)
    li      t1, CS_CLOSING
    bne     t0, t1, 61f
    ld      t0, C_FLAGS(s1)                 # closing: answer with CONNECTION_CLOSE again
    ori     t0, t0, CF_CLOSE_FRAME
    sd      t0, C_FLAGS(s1)
    j       9f
61: ld      s4, SC_PKT_RESULT(s10)          # the packet number
    mv      a0, s6
    addi    a1, s10, SC_PKT_RESULT
    addi    a2, sp, FL
    call    quic_recv_pn
    bnez    a0, 9f
    ld      t0, FL(sp)
    bnez    t0, 9f
    ld      t0, SP_LARGEST_RECV(s6)
    li      t1, -1
    beq     t0, t1, 7f
    bgeu    t0, s4, 71f
7:  sd      s4, SP_LARGEST_RECV(s6)
    ld      t0, ST_NOW(s9)
    sd      t0, SP_RECV_TIME(s6)
71: ld      t0, C_FLAGS(s1)
    ORV     t0, CF_GOT_PACKET
    BICV    t0, CF_ELICIT_SENT
    sd      t0, C_FLAGS(s1)
    ld      t0, (SC_PKT_RESULT + 8)(s10)
    addi    a0, s10, SC_PKT_BUF
    add     a0, a0, t0
    ld      a1, (SC_PKT_RESULT + 16)(s10)
    mv      a2, s2
    call    quic_frames
    beqz    a0, 72f
    li      t0, -1
    beq     a0, t0, 9f                      # CONNECTION_CLOSE: draining
    sd      a0, FL(sp)
    li      t0, QUIC_ERR_PROTOCOL
    sd      t0, (FL + 8)(sp)
    mv      a0, s1
    addi    a1, s9, ST_NOW
    addi    a2, sp, FL
    addi    a3, sp, (FL + 8)
    call    quic_conn_close
    j       9f
72: andi    t0, a1, 1                       # ack-eliciting: an ACK is due
    beqz    t0, 74f
    ld      t0, SP_ACK_COUNT(s6)
    addi    t0, t0, 1
    sd      t0, SP_ACK_COUNT(s6)
    li      t1, SPACE_APP
    bne     s2, t1, 73f
    li      t1, 2
    bgeu    t0, t1, 73f
    ld      t0, ST_NOW(s9)
    li      t1, 25000                       # our max_ack_delay
    add     t0, t0, t1
    ld      t1, SP_ACK_AT(s6)
    bgeu    t0, t1, 75f
    mv      t1, t0
75: sd      t1, SP_ACK_AT(s6)
    j       74f
73: ld      t0, SP_FLAGS(s6)
    ori     t0, t0, SPF_ACK_NOW
    sd      t0, SP_FLAGS(s6)
74: mv      a0, s1
    addi    a1, s9, ST_NOW
    addi    a2, s9, (ST_CONFIG + QUIC_CFG_KEEP_ALIVE)
    call    quic_idle_reset
    ld      t0, C_ROLE(s1)                  # a server: a Handshake packet validates the address and ends Initial
    beqz    t0, 9f
    li      t1, SPACE_HANDSHAKE
    bne     s2, t1, 9f
    ld      t0, C_FLAGS(s1)
    ori     t0, t0, CF_VALIDATED
    sd      t0, C_FLAGS(s1)
    INITIAL_REQUEST PK_FRAME
    call    quic_discard_space
    j       9f
8:
    CLEAR_EQUAL 16, PK_WIRE
9:  LEAVE   SPACE_PTR_LOCALS, PK_FRAME
END_FUNCTION quic_packet_in

/*
 * quic_try_open(keys) -> 0 when the packet at s3 (s5 bytes, the packet
 * number at s4) opens with the keys: it is copied to the packet buffer of the
 * scratch and opened there (quic_unprotect, then quic_open), the result in
 * SC_PKT_RESULT. Else the error; when quic_unprotect gave QUIC_OK, the buffer
 * then holds the packet without header protection.
 * s6 the space record.
 */
LOCAL_FUNCTION quic_try_open
    ENTER   COPY_LOCALS
    mv      s7, a0
    addi    a0, s10, SC_PKT_BUF
    mv      a1, s3
    mv      a2, s5
    COPY_BYTES 0
    mv      a0, s7
    addi    a1, s10, SC_PKT_BUF
    mv      a2, s4
    mv      a3, s5
    SCR     a4, SC_PKT_WORK
    call    quic_unprotect
    bnez    a0, 9f
    mv      a0, s7
    addi    a1, s10, SC_PKT_BUF
    mv      a2, s4
    mv      a3, s5
    ld      a4, SP_LARGEST_RECV(s6)
    SCR     a5, SC_PKT_WORK
    addi    a6, s10, SC_PKT_RESULT
    call    quic_open
9:  LEAVE   COPY_LOCALS
END_FUNCTION quic_try_open

/* ---------------------------------------------------------------- Frames */

.set V2_CALL_FRAME, 64
/* Adapt an unaligned frame cursor to the pair decoder's aligned inputs. */
.macro QUIC_V2_WIRE
    bgeu    a0, a1, 96f
    sd      a0, (FL + 48)(sp)
    sub     a3, a1, a0
    li      a4, 16
    bleu    a3, a4, 95f
    mv      a3, a4
95: sd      a3, (FL + 16)(sp)
    addi    a4, sp, FL
    li      a5, 0
97: add     a6, a0, a5
    lbu     a6, 0(a6)
    add     a7, a4, a5
    sb      a6, 0(a7)
    addi    a5, a5, 1
    bltu    a5, a3, 97b
    mv      a0, a4
    addi    a1, a4, 16
    addi    a2, a4, 24
    call    quic_v2
    bnez    a0, 96f
    ld      a0, (FL + 40)(sp)
    ld      a2, (FL + 48)(sp)
    add     a0, a0, a2
    j       98f
96: li      a0, 0
98:
.endm

/*
 * quic_frames(p, n, space) -> a0 0, -1 after a CONNECTION_CLOSE, or the error
 * code; a1 bit 0 when the packet is ack-eliciting. The frames of a packet in
 * order (RFC 9000 section 19); Initial and Handshake packets carry PADDING,
 * PING, ACK, CRYPTO and CONNECTION_CLOSE only (section 12.4).
 * s1 the connection, s2 position, s3 end, s4 space, s5 ack-eliciting, s6 type.
 */
.set QFA_CALL, FL + V2_CALL_FRAME + COPY_LOCALS
.set QFA_CALL_FRAME, ((QFA_SIZE + QFA_RESULT_SIZE + 15) & -16)

LOCAL_FUNCTION quic_frames
    ENTER   V2_CALL_FRAME + COPY_LOCALS + QFA_CALL_FRAME, 0, 2
    mv      s2, a0
    add     s3, a0, a1
    mv      s4, a2
    li      s5, 0
    beqz    a1, 80f                         # a packet with no frames
1:  bgeu    s2, s3, 90f
    mv      a0, s2
    mv      a1, s3
    QUIC_VGET_WIRE (FL)
    beqz    a0, 81f
    mv      s2, a0
    mv      s6, a1
    beqz    s6, 1b                          # PADDING
    li      t0, SPACE_APP
    beq     s4, t0, 2f
    li      t0, 0x03
    bgeu    t0, s6, 2f
    li      t0, 0x06
    beq     s6, t0, 2f
    li      t0, 0x1C
    beq     s6, t0, 2f
    j       80f
2:  li      t0, 0x02
    beq     s6, t0, 20f
    li      t0, 0x03
    beq     s6, t0, 20f
    li      t0, 0x1C
    beq     s6, t0, 28f
    li      t0, 0x1D
    beq     s6, t0, 28f
    ori     s5, s5, 1                       # every other frame is ack-eliciting
    li      t0, 0x01
    beq     s6, t0, 1b
    li      t0, 0x04
    beq     s6, t0, 21f
    li      t0, 0x05
    beq     s6, t0, 22f
    li      t0, 0x06
    beq     s6, t0, 23f
    li      t0, 0x07
    beq     s6, t0, 24f
    li      t0, 0x0F
    bgeu    t0, s6, 25f
    li      t0, 0x10
    beq     s6, t0, 30f
    li      t0, 0x11
    beq     s6, t0, 31f
    li      t0, 0x12
    beq     s6, t0, 32f
    li      t0, 0x14
    bgeu    t0, s6, 33f
    li      t0, 0x15
    beq     s6, t0, 34f
    li      t0, 0x17
    bgeu    t0, s6, 33f
    li      t0, 0x18
    beq     s6, t0, 25f
    li      t0, 0x19
    beq     s6, t0, 33f
    li      t0, 0x1A
    beq     s6, t0, 37f
    li      t0, 0x1B
    beq     s6, t0, 38f
    li      t0, 0x1E
    beq     s6, t0, 39f
    j       81f
20: addi    a1, sp, QFA_CALL                # ACK
    sub     t0, s1, s9
    sd      t0, QFA_CONN(a1)
    sd      s4, QFA_SPACE(a1)
    sd      s6, QFA_TYPE(a1)
    addi    a2, s10, SC_PKT_BUF
    sub     t0, s2, a2
    sd      t0, QFA_FIRST(a1)
    sub     t0, s3, a2
    sd      t0, QFA_END(a1)
    mv      a0, s9
    SCR     a3, SC_ACK_WORK
    li      t0, SC_ACK_WORK_SIZE
    sd      t0, 0(a3)
    addi    a4, a1, QFA_SIZE
    call    quic_frame_ack
    ld      a1, (QFA_CALL + QFA_SIZE + QFA_ERROR)(sp)
    bnez    a1, 98f
    ld      s2, (QFA_CALL + QFA_SIZE + QFA_NEXT)(sp)
    add     s2, s2, s10
    addi    s2, s2, SC_PKT_BUF
    j       1b
21: addi    a0, s10, SC_PKT_BUF             # RESET_STREAM
    sub     t0, s2, a0
    sub     t1, s3, a0
    addi    a1, sp, FL
    sd      t0, 0(a1)
    sd      t1, 8(a1)
    addi    a2, sp, (FL + 24)
    call    quic_v3
    bnez    a0, 81f
    ld      s2, (FL + 48)(sp)
    add     s2, s2, s10
    addi    s2, s2, SC_PKT_BUF
    sub     a1, s1, s9
    sd      a1, (FL + 16)(sp)
    li      t0, 1
    sd      t0, (FL + 48)(sp)
    mv      a0, s9
    addi    a1, sp, (FL + 16)
    addi    a2, sp, FL
    call    quic_on_reset_stream
    ld      a0, FL(sp)
    j       61f
22: mv      a0, s2                          # STOP_SENDING
    mv      a1, s3
    QUIC_V2_WIRE
    beqz    a0, 81f
    mv      s2, a0
    sub     a1, s1, s9
    sd      a1, (FL + 16)(sp)
    mv      a0, s9
    addi    a1, sp, (FL + 16)
    addi    a2, sp, FL
    call    quic_on_stop_sending
    ld      a0, FL(sp)
    j       61f
23: mv      a0, s2                          # CRYPTO
    mv      a1, s3
    QUIC_V2_WIRE
    beqz    a0, 81f
    ld      t0, (FL + 32)(sp)
    sub     t1, s3, a0
    bltu    t1, t0, 81f
    add     s2, a0, t0
    mv      a2, a0
    mv      a0, s4
    ld      a1, (FL + 24)(sp)
    add     t1, a1, t0                     # RFC 9000 section 19.6
    srli    t1, t1, 62
    bnez    t1, 81f
    mv      a3, t0
    call    quic_on_crypto
    j       61f
24: ld      t0, C_ROLE(s1)                  # NEW_TOKEN: for a client, not used
    bnez    t0, 80f
    mv      a0, s2
    mv      a1, s3
    QUIC_VGET_WIRE (FL), 81f
    sub     t1, s3, a0
    bltu    t1, a1, 81f
    beqz    a1, 81f
    add     s2, a0, a1
    j       1b
25: mv      a0, s9                          # STREAM or NEW_CONNECTION_ID
    addi    a1, sp, FL
    addi    a2, s10, SC_PKT_BUF
    sub     t0, s1, a0
    sub     t1, s2, a2
    sub     t2, s3, a2
    sd      t0, 0(a1)
    sd      t1, 8(a1)
    sd      t2, 16(a1)
    sd      s6, 24(a1)
    addi    a3, a1, 32
    li      t0, 0x18
    bne     s6, t0, 26f
    call    quic_frame_new_cid
    j       27f
26: call    quic_frame_stream
27: bnez    a0, 81f
    ld      a0, (FL + 32)(sp)
    ld      s2, (FL + 40)(sp)
    add     s2, s2, s10
    addi    s2, s2, SC_PKT_BUF
    j       61f
30: mv      a0, s2                          # MAX_DATA
    mv      a1, s3
    QUIC_VGET_WIRE (FL), 81f
    mv      s2, a0
    LDX     t0, s1, C_TX_MAX
    bgeu    t0, a1, 1b
    SDX     a1, s1, C_TX_MAX
    j       1b
31: mv      a0, s2                          # MAX_STREAM_DATA
    mv      a1, s3
    QUIC_V2_WIRE
    beqz    a0, 81f
    mv      s2, a0
    sub     a1, s1, s9
    sd      a1, (FL + 16)(sp)
    mv      a0, s9
    addi    a1, sp, (FL + 16)
    addi    a2, sp, FL
    call    quic_on_max_stream_data
    ld      a0, FL(sp)
    j       61f
32: mv      a0, s2                          # MAX_STREAMS (bidirectional)
    mv      a1, s3
    QUIC_VGET_WIRE (FL), 81f
    mv      s2, a0
    li      t0, 1
    slli    t0, t0, 60
    bltu    t0, a1, 81f
    LDX     t0, s1, C_P_STREAMS
    bgeu    t0, a1, 1b
    SDX     a1, s1, C_P_STREAMS
    mv      a0, s9
    sub     t0, s1, a0
    sd      t0, FL(sp)
    addi    a1, sp, FL
    call    quic_assign_ids
    j       1b
33: mv      a0, s2                          # MAX_STREAMS (uni), DATA_BLOCKED, STREAMS_BLOCKED, RETIRE_CONNECTION_ID: one varint
    mv      a1, s3
    QUIC_VGET_WIRE (FL), 81f
    mv      s2, a0
    j       36f
34: mv      a0, s2                          # STREAM_DATA_BLOCKED: two varints
    mv      a1, s3
    QUIC_V2_WIRE
    beqz    a0, 81f
    mv      s2, a0
    j       1b
37: sub     t0, s3, s2                      # PATH_CHALLENGE
    li      t1, 8
    bltu    t0, t1, 81f
    ADDX    a0, s1, C_CHALLENGE
    mv      a1, s2
    li      a2, 8
    COPY_BYTES V2_CALL_FRAME
    addi    s2, s2, 8
    ld      t0, C_FLAGS(s1)
    ORV     t0, CF_CHALLENGE
    sd      t0, C_FLAGS(s1)
    j       1b
38: sub     t0, s3, s2                      # PATH_RESPONSE: we send no challenge
    li      t1, 8
    bltu    t0, t1, 81f
    addi    s2, s2, 8
    j       1b
39: ld      t0, C_ROLE(s1)                  # HANDSHAKE_DONE: for a client
    bnez    t0, 80f
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_CONFIRMED
    bnez    t0, 1b
    CONNECTION_REQUEST
    call    quic_confirm
    j       1b
36: li      t0, 0x19                        # Only RETIRE_CONNECTION_ID checks the sequence.
    bne     s6, t0, 1b
    bnez    a1, 80f
    j       1b
28: addi    a0, s10, SC_PKT_BUF             # CONNECTION_CLOSE
    addi    a1, sp, FL
    ld      t0, (FL + 32)(sp)
    addi    t0, t0, 1
    bne     s2, t0, 80f
    li      t0, 0x1C
    beq     s6, t0, 29f
    addi    s2, s2, -1                       # one-byte application type
29: sub     t0, s2, a0
    sd      t0, 0(a1)
    sub     t0, s3, a0
    sd      t0, 8(a1)
    sd      s6, 16(a1)
    mv      a2, s1
    addi    a3, s9, ST_NOW
    call    quic_frame_close
    bnez    a0, 81f
    li      a0, -1
    j       99f
61: bnez    a0, 97f                         # a0 the error
    j       1b
80: li      a0, ERR_PROTOCOL
    j       99f
81: li      a0, ERR_FRAME_ENCODING
    j       99f
90: li      a0, 0
    j       99f
97: j       99f
98: mv      a0, a1
99: mv      a1, s5
    LEAVE   V2_CALL_FRAME + COPY_LOCALS + QFA_CALL_FRAME, 0, 2
END_FUNCTION quic_frames

/* quic_v2(wire, available, out) -> status. Publish only after both reads. */
LOCAL_FUNCTION quic_v2
    ENTER   VGET_FRAME
    mv      s1, a0
    ld      s2, 0(a1)
    add     s2, s1, s2                    # one past the accessible wire extent
    mv      s3, a2
    addi    a2, sp, (FL + 16)
    call    quic_vget
    bnez    a0, 9f
    ld      t0, (FL + 16)(sp)             # first width
    ld      s4, (FL + 24)(sp)             # first value
    add     a0, s1, t0
    mv      a1, s2
    QUIC_VGET_WIRE (FL)
    beqz    a0, 8f
    sub     t0, a0, s1
    sd      s4, 0(s3)
    sd      a1, 8(s3)
    sd      t0, 16(s3)
    li      a0, 0
    j       9f
8:  li      a0, 2
9:  LEAVE   VGET_FRAME
END_FUNCTION quic_v2

/* quic_v3(packet, bounds, out) -> status. See docs/reference/packets.md#function-quic_v3. */
LOCAL_FUNCTION quic_v3
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    ld      a1, 8(a1)
    li      t1, 3
1:  bgeu    t0, a1, 8f
    add     a7, a0, t0
    lbu     a3, 0(a7)
    srli    a4, a3, 6
    li      a6, 1
    sll     a4, a6, a4
    sub     a5, a1, t0
    bltu    a5, a4, 8f
    add     a4, a4, t0
    andi    a5, a3, 0x3f
    addi    t0, t0, 1
2:  bgeu    t0, a4, 3f
    add     a7, a0, t0
    lbu     a7, 0(a7)
    slli    a5, a5, 8
    or      a5, a5, a7
    addi    t0, t0, 1
    j       2b
3:  sd      a5, 0(a2)
    addi    a2, a2, 8
    addi    t1, t1, -1
    bnez    t1, 1b
    sd      t0, 0(a2)
    li      a0, 0
    ret
8:  li      a0, 2
    ret
END_FUNCTION quic_v3
.space 112

/* quic_frame_ack(state, request, packet, scratch, result) -> status.
 * See docs/reference/packets.md#function-quic_frame_ack.
 */
.set QFA_OUT_SLOT, FL + V2_CALL_FRAME + SPACE_PTR_LOCALS + QOA_SIZE
.set QFA_PACKET_SLOT, QFA_OUT_SLOT + 8
LOCAL_FUNCTION quic_frame_ack
    ENTER   V2_CALL_FRAME + SPACE_PTR_LOCALS + QOA_SIZE + 16
    mv      s9, a0
    mv      s10, a3
    ld      s1, QFA_CONN(a1)
    add     s1, s1, s9
    ld      s4, QFA_SPACE(a1)
    ld      t0, QFA_TYPE(a1)
    sd      t0, (SC_FRAME + 32)(s10)
    sd      zero, (SC_FRAME + 40)(s10)
    ld      s3, QFA_END(a1)
    add     s3, s3, a2
    sd      a4, QFA_OUT_SLOT(sp)
    sd      a2, QFA_PACKET_SLOT(sp)
    SCR     s5, SC_ACK_RANGES
    mv      a0, a2
    addi    a1, a1, QFA_FIRST
    addi    a2, s10, SC_FRAME
    call    quic_v3                         # largest, delay, range count
    bnez    a0, 8f
    ld      s2, QFA_PACKET_SLOT(sp)
    ld      t0, (SC_FRAME + 24)(s10)
    add     s2, s2, t0
    mv      a1, s4                           # the largest: below the next packet number
    SPACE_PTR V2_CALL_FRAME
    ld      t1, SP_NEXT_PN(a0)
    ld      t0, SC_FRAME(s10)
    bgeu    t0, t1, 7f
    ld      s6, (SC_FRAME + 16)(s10)
    ld      t0, (SC_FRAME + 8)(s10)         # the delay, in microseconds
    LDX     t1, s1, C_P_ACK_EXP
    sll     t2, t0, t1
    srl     t3, t2, t1
    beq     t0, t3, 10f
    li      t2, -1                         # saturate if the shift discarded bits
10: sd      t2, (SC_FRAME + 24)(s10)
    mv      a0, s2                          # the first range
    mv      a1, s3
    QUIC_VGET_WIRE (FL)
    beqz    a0, 8f
    mv      s2, a0
    ld      t0, SC_FRAME(s10)
    bltu    t0, a1, 6f
    sub     s7, t0, a1
    sd      s7, 0(s5)
    sd      t0, 8(s5)
    li      s8, 1
1:  beqz    s6, 3f
    mv      a0, s2
    mv      a1, s3
    QUIC_V2_WIRE
    beqz    a0, 8f
    mv      s2, a0
    ld      t0, (FL + 24)(sp)
    ld      t1, (FL + 32)(sp)
    addi    t2, t0, 2
    bltu    s7, t2, 6f
    sub     t3, s7, t2                      # the largest of this range
    bltu    t3, t1, 6f
    sub     s7, t3, t1
    li      t4, SC_ACK_CAP
    bgeu    s8, t4, 6f
    slli    t4, s8, 4
    add     t4, s5, t4
    sd      s7, 0(t4)
    sd      t3, 8(t4)
    addi    s8, s8, 1
    addi    s6, s6, -1
    j       1b
3:  ld      t0, (SC_FRAME + 32)(s10)
    li      t1, 0x03
    bne     t0, t1, 4f
    ld      a0, QFA_PACKET_SLOT(sp)         # ECN counts
    sub     t0, s2, a0
    sub     t1, s3, a0
    sd      t0, FL(sp)
    sd      t1, (FL + 8)(sp)
    addi    a1, sp, FL
    addi    a2, sp, (FL + 16)
    call    quic_v3
    bnez    a0, 8f
    ld      s2, QFA_PACKET_SLOT(sp)
    ld      t0, (FL + 40)(sp)
    add     s2, s2, t0
4:  addi    a1, sp, (FL + V2_CALL_FRAME + SPACE_PTR_LOCALS)
    sub     t0, s1, s9
    sd      t0, QOA_CONN(a1)
    sd      s4, QOA_SPACE(a1)
    sd      s8, QOA_COUNT(a1)
    ld      t0, (SC_FRAME + 24)(s10)
    sd      t0, QOA_DELAY(a1)
    mv      a0, s9
    mv      a2, s5
    call    quic_on_ack
    li      a1, 0
    j       5f
6:  li      a1, ERR_FRAME_ENCODING
    j       5f
7:  li      a1, ERR_PROTOCOL
5:  ld      t1, QFA_PACKET_SLOT(sp)
    sub     t0, s2, t1
    j       9f
8:  li      t0, 0
    li      a1, ERR_FRAME_ENCODING
9:  ld      t1, QFA_OUT_SLOT(sp)
    sd      t0, QFA_NEXT(t1)
    sd      a1, QFA_ERROR(t1)
    li      a0, QUIC_OK
    LEAVE   V2_CALL_FRAME + SPACE_PTR_LOCALS + QOA_SIZE + 16
END_FUNCTION quic_frame_ack

/*
 * quic_frame_stream(state, request, packet, outcome) -> status.
 * Test type bits 8, 4 and 2 in turn for ID, OFF and LEN. Stage zero
 * for absent fields and check the body before entering the receiver.
 */
LOCAL_FUNCTION quic_frame_stream
    ENTER   16, 0, 1
    mv      s1, a0
    mv      s2, a2
    mv      s3, a3
    ld      t2, 0(a1)
    ld      t0, 8(a1)
    ld      s4, 24(a1)
    ld      a1, 16(a1)
    sd      t2, 80(sp)
    mv      a0, s2
    addi    a2, sp, 88
    li      t1, 8
1:  li      a5, 0
    and     t2, s4, t1
    beqz    t2, 3f
    bgeu    t0, a1, 8f
    add     a7, a0, t0
    lbu     a3, 0(a7)
    srli    a4, a3, 6
    li      a6, 1
    sll     a4, a6, a4
    sub     a5, a1, t0
    bltu    a5, a4, 8f
    add     a4, a4, t0
    andi    a5, a3, 0x3f
    addi    t0, t0, 1
2:  bgeu    t0, a4, 3f
    add     a7, a0, t0
    lbu     a7, 0(a7)
    slli    a5, a5, 8
    or      a5, a5, a7
    addi    t0, t0, 1
    j       2b
3:  sd      a5, 0(a2)
    addi    a2, a2, 8
    srli    t1, t1, 1
    li      t2, 1
    bne     t1, t2, 1b
    sub     t2, a1, t0
    ld      t3, 104(sp)
    bltu    t2, t3, 8f
    andi    t4, s4, 2
    bnez    t4, 4f
    mv      t3, t2
4:  sd      t3, 104(sp)
    add     s5, t0, t3
    andi    t2, t0, 7
    andi    t3, s4, 1
    sd      t2, 112(sp)
    sd      t3, 120(sp)
    andi    t0, t0, -8
    mv      a0, s1
    addi    a1, sp, 80
    add     a2, s2, t0
    mv      a3, s3
    call    quic_on_stream_frame
    sd      s5, 8(s3)
    j       9f
8:  li      a0, 2
9:  LEAVE   16, 0, 1
END_FUNCTION quic_frame_stream
.space 160  /* retain downstream function placement */

/*
 * quic_frame_close(packet, bounds, conn, now) -> status
 * Decode error, frame type and length for transport close, or the already
 * identified type, error and length for application close. The reason must
 * fit before any connection update. The caller stops at this frame.
 */
LOCAL_FUNCTION quic_frame_close
    ENTER   48
    mv      s1, a2
    mv      s2, a3
    mv      s3, a1
    addi    a2, sp, 112
    call    quic_v3
    bnez    a0, 9f
    ld      t0, 8(s3)
    ld      t1, 136(sp)
    sub     t0, t0, t1
    ld      t1, 128(sp)
    bltu    t0, t1, 8f
    li      t0, QUIC_ERR_PEER
    sd      t0, C_REASON(s1)
    mv      a0, s1
    mv      a1, s2
    addi    a2, sp, 112
    ld      t0, 16(s3)
    li      t1, 0x1C
    beq     t0, t1, 1f
    addi    a2, sp, 120
1:  call    quic_conn_drain
    j       9f
8:  li      a0, 2
9:  LEAVE   48
END_FUNCTION quic_frame_close
.space 224  /* retain the placement of downstream linked functions */

/*
 * quic_frame_new_cid(state, request, packet, outcome) -> status.
 * The shared frame request supplies the connection offset and the bounded
 * packet cursor. Read the sequence number and retirement floor first.
 */
LOCAL_FUNCTION quic_frame_new_cid
    ENTER   16, 0, 1
    mv      s1, a0
    mv      s2, a2
    mv      s3, a3
    ld      t2, 0(a1)
    ld      t0, 8(a1)
    ld      a1, 16(a1)
    sd      t2, 80(sp)
    mv      a0, s2
    addi    a2, sp, 88
    li      t1, 16
1:  bgeu    t0, a1, 8f
    add     a7, a0, t0
    lbu     a3, 0(a7)
    srli    a4, a3, 6
    li      a6, 1
    sll     a4, a6, a4
    sub     a5, a1, t0
    bltu    a5, a4, 8f
    add     a4, a4, t0
    andi    a5, a3, 0x3f
    addi    t0, t0, 1
2:  bgeu    t0, a4, 3f
    add     a7, a0, t0
    lbu     a7, 0(a7)
    slli    a5, a5, 8
    or      a5, a5, a7
    addi    t0, t0, 1
    j       2b
3:  sd      a5, 0(a2)
    addi    a2, a2, 8
    srli    t1, t1, 1
    li      t2, 4
    bne     t1, t2, 1b
    # Check both integers, the CID extent and all 16 token bytes before any write.
    ld      s4, 88(sp)
    ld      a0, 80(sp)
    add     s1, s1, a0
    bltu    s4, a5, 8f
    bgeu    t0, a1, 8f
    add     t2, s2, t0
    lbu     a3, 0(t2)
    addi    t0, t0, 1
    beqz    a3, 8f
    li      a7, QUIC_CID_MAX
    bltu    a7, a3, 8f
    sub     a7, a1, t0
    addi    a1, a3, 16
    bltu    a7, a1, 8f
    add     a1, a1, t0
    add     s2, s2, t0
    ld      a7, C_RCID(s1)
    beqz    a7, 70f
    ld      a2, C_RETIRE_SEQ(s1)
    ld      a7, C_RETIRE_PRIOR(s1)
    bgeu    a5, a7, 10f
    mv      a5, a7
10: ld      a4, C_RCID_SEQ(s1)
    ld      a6, C_NCID_SEQ(s1)
    bgeu    s4, a5, 11f
    # An already retired sequence still needs a retirement frame.
    li      t2, -1
    beq     a2, t2, 12f
    bne     a2, s4, 71f
12: mv      a2, s4
    j       60f
11: bgeu    a4, a5, 20f
    # Only one distinct unsent retirement fits in the connection.
    bltu    a6, a5, 71f
    li      t2, -1
    beq     a2, t2, 13f
    bne     a2, a4, 71f
13: mv      a2, a4
    ld      a7, C_FLAGS(s1)
    li      t2, CF_RESET_TOKEN
    or      a7, a7, t2
    sd      a7, C_FLAGS(s1)
    addi    a0, s1, C_RCID
    li      t2, -1
    beq     a6, t2, 30f
    # Promote the surviving spare, including its original reset token.
    ld      a7, (C_NCID + 0)(s1)
    sd      a7, 0(a0)
    ld      a7, (C_NCID + 8)(s1)
    sd      a7, 8(a0)
    ld      a7, (C_NCID + 16)(s1)
    sd      a7, 16(a0)
    ld      a7, (C_NCID + 24)(s1)
    sd      a7, 24(a0)
    ld      a7, (C_NCID + 32)(s1)
    sd      a7, 32(a0)
    ld      a7, (C_NCID + 40)(s1)
    sd      a7, 40(a0)
    ld      a7, (C_NCID + 48)(s1)
    sd      a7, 48(a0)
    beq     s4, a6, 21f
    j       22f
20: bgeu    a6, a5, 23f
    li      t2, -1
    beq     a2, t2, 14f
    bne     a2, a6, 71f
14: mv      a2, a6
    bne     s4, a4, 22f
21: li      a7, NONE
    sd      a7, C_NCID_SEQ(s1)
    j       60f
23: beq     s4, a4, 60f
    beq     s4, a6, 60f
    li      t2, -1
    beq     a6, t2, 22f
    j       71f
22: addi    a0, s1, C_NCID
30:
    # Install one padded connection ID, sequence number and token.
    sd      a3, 0(a0)
    sd      zero, 8(a0)
    sd      zero, 16(a0)
    sd      zero, 24(a0)
    sd      s4, 32(a0)
    addi    a0, a0, 8
    li      t0, 0
31: add     t2, s2, t0
    lbu     a7, 0(t2)
    add     t2, a0, t0
    sb      a7, 0(t2)
    addi    t0, t0, 1
    bltu    t0, a3, 31b
    add     s2, s2, a3
    addi    a0, a0, 32
    li      t0, 0
    li      a3, 16
32: add     t2, s2, t0
    lbu     a7, 0(t2)
    add     t2, a0, t0
    sb      a7, 0(t2)
    addi    t0, t0, 1
    bltu    t0, a3, 32b
60: sd      a5, C_RETIRE_PRIOR(s1)
    sd      a2, C_RETIRE_SEQ(s1)
    li      a7, 0
    j       72f
70: li      a7, ERR_PROTOCOL
    j       72f
71: li      a7, ERR_CID_LIMIT
72: sd      a7, 0(s3)
    sd      a1, 8(s3)
    li      a0, 0
    j       9f
8:  li      a0, 2
9:  LEAVE   16, 0, 1
END_FUNCTION quic_frame_new_cid
.space 64  /* retain downstream function placement */

/*
 * quic_on_crypto(space, offset, data, len) -> 0 or the error code: CRYPTO
 * data joins the receive block of the space (at most 4 separate ranges, the
 * block CRYPTO_ROOM bytes), then TLS takes the messages that are complete.
 * s1 the connection, s2 the space record, s3 offset, s4 data, s5 len,
 * s6 the block, s7 space, s8 end.
 */
LOCAL_FUNCTION quic_on_crypto
    ENTER   SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS
    mv      s7, a0
    mv      s3, a1
    mv      s4, a2
    mv      s5, a3
    mv      a1, s7
    SPACE_PTR 0
    mv      s2, a0
    ld      s6, SP_CRX(s2)
    bnez    s6, 1f
    li      a0, CRYPTO_ROOM
    HEAP_ALLOC SPACE_PTR_LOCALS + COPY_LOCALS
    beqz    a0, 7f
    mv      s6, a0
    sd      s6, SP_CRX(s2)
    sd      zero, SP_CRX_BASE(s2)
    sd      zero, SP_CRX_DONE(s2)
    sd      zero, SP_CRX_NR(s2)
1:  ld      t0, SP_CRX_BASE(s2)
    add     t1, s3, s5
    bgeu    t0, t1, 8f                      # taken already
    bgeu    s3, t0, 2f
    sub     t2, t0, s3
    add     s4, s4, t2
    sub     s5, s5, t2
    mv      s3, t0
2:  sub     s3, s3, t0                      # block offsets
    add     s8, s3, s5
    li      t1, CRYPTO_ROOM
    bltu    t1, s8, 6f
    beqz    s5, 8f
    ld      t0, SP_CRX_NR(s2)               # a fifth separate range does not fit
    andi    t0, t0, 0xFF
    li      t1, 4
    bltu    t0, t1, 3f
    # Borrow SPACE_PTR's dead locals and the first COPY_BYTES word.
    addi    a0, s2, SP_CRX_NR
    sd      s3, FL(sp)
    sd      s8, (FL + 8)(sp)
    addi    a1, sp, FL
    addi    a2, sp, (FL + 16)
    call    quic_crx_touches
    ld      t0, (FL + 16)(sp)
    beqz    t0, 6f
3:  add     a0, s9, s6
    add     a0, a0, s3
    mv      a1, s4
    mv      a2, s5
    COPY_BYTES SPACE_PTR_LOCALS
    addi    a0, s2, SP_CRX_NR
    sd      s3, FL(sp)
    sd      s8, (FL + 8)(sp)
    li      t0, 4
    sd      t0, (FL + 16)(sp)
    addi    a1, sp, FL
    call    quic_ranges_add
    mv      a0, s7
    call    quic_tls_feed
    j       9f
6:  li      a0, ERR_CRYPTO_BUFFER
    j       9f
7:  li      a0, ERR_INTERNAL
    j       9f
8:  li      a0, 0
9:  LEAVE   SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS
END_FUNCTION quic_on_crypto

/* quic_crx_touches(received, query, touches) -> status. A leaf. */
LOCAL_FUNCTION quic_crx_touches
    UNWIND_END_PROLOGUE
    ld      a3, 0(a0)
    ld      a4, 0(a1)
    ld      a5, 8(a1)
    addi    a0, a0, 8
    li      a1, 0
1:  beqz    a3, 8f
    ld      a6, 0(a0)
    ld      a7, 8(a0)
    addi    a0, a0, 16
    addi    a3, a3, -1
    bltu    a5, a6, 1b
    bltu    a7, a4, 1b
    li      a1, 1
8:  sd      a1, 0(a2)
    li      a0, 0
    ret
END_FUNCTION quic_crx_touches

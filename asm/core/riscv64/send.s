/*
 * Sending (RFC 9000 sections 12, 13, 14 and 17): datagrams of up to three
 * coalesced packets, their frames by priority, the padding of datagrams with
 * Initial packets, packet protection, the records for recovery, the
 * anti-amplification limit and the congestion window.
 * s1 the connection in every function here.
 */

.set PN_LEN, 4                          /* every packet number is sent in 4 bytes */
.set TAG_LEN, 16

/* One packet of the datagram being built, PK_SIZE bytes on the stack of quic_datagram. */
.set PK_START, 0                        /* byte offset from datagram base */
.set PK_HEADER, 8                       /* header bytes */
.set PK_PAYLOAD, 16                     /* payload bytes */
.set PK_PN, 24
.set PK_SPACE, 32
.set PK_FLAGS, 40                       /* SRF_* */
.set PK_NREFS, 48
.set PK_LEN_AT, 56                      /* datagram offset of the long Length field, or 0 */
.set PK_REFS, 64                        /* SR_MAX_FRAMES refs */
.set PK_SIZE, 64 + 16 * SR_MAX_FRAMES

/* ---------------------------------------------------------------- Datagrams */

.set QDG_CALL_FRAME, (QDG_REQUEST_SIZE + QDG_DATA + MAX_DATAGRAM + 15) & ~15

/*
 * quic_conn_output(state, connection_offset, scratch): append SEND actions
 * for the connection at the borrowed, valid state-relative offset.
 * Returns QUIC_OK, including when room, credit, or sendable work runs out.
 */
LOCAL_FUNCTION quic_conn_output
    ENTER   COPY_LOCALS + 32, QDG_CALL_FRAME
    mv      s9, a0
    ld      s1, 0(a1)
    add     s1, s9, s1
    mv      s10, a2
1:  ld      t0, C_STATE(s1)
    li      t1, CS_DRAINING
    bgeu    t0, t1, 9f
    ld      t0, C_ROLE(s1)
    beqz    t0, 2f
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_VALIDATED
    bnez    t0, 2f
    # Match recovery's unsigned 128-bit comparison: 3*rx >= tx + MAX_DATAGRAM.
    LDX     t0, s1, C_RX_BYTES
    li      t1, 3
    mulhu   t2, t0, t1
    mul     t0, t0, t1
    LDX     t3, s1, C_TX_BYTES
    addi    t1, t3, MAX_DATAGRAM
    sltu    t3, t1, t3
    bltu    t2, t3, 8f
    bne     t2, t3, 2f
    bltu    t0, t1, 8f
2:  ld      a0, SC_ACTIONS(s10)
    addi    a1, s10, SC_RESERVE
    addi    a2, s10, SC_ROOM
    call    quic_room
    ld      a0, SC_ROOM(s10)
    li      t0, (QUIC_ACT_DATA + MAX_DATAGRAM + 8)
    bltu    a0, t0, 9f
    # Save ordinary congestion admission before the packet builder updates flight.
    LDX     t0, s1, C_CWND
    LDX     t1, s1, C_IN_FLIGHT
    sltu    s5, t0, t1
    sub     t0, t0, t1
    sltiu   t0, t0, MAX_DATAGRAM
    or      s5, s5, t0
    seqz    s5, s5
    sub     t0, s1, s9
    sd      t0, (FL + QDG_CONN)(sp)
    li      s2, MAX_DATAGRAM
    sd      s2, (FL + QDG_MAX)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    mv      a2, s10
    addi    a3, sp, (FL + QDG_REQUEST_SIZE)
    call    quic_datagram
    bnez    a0, 9f
    ld      s3, (FL + QDG_REQUEST_SIZE + QDG_LEN)(sp)
    beqz    s3, 7f
    addi    a1, s3, (QUIC_ACT_DATA + 7)
    andi    a1, a1, -8
    li      a0, QUIC_ACTION_SEND
    APPEND_ACTION (FL + COPY_LOCALS + QDG_CALL_FRAME), 9f
    mv      s4, a0
    ld      t0, C_SOCKET(s1)
    sd      t0, QUIC_ACT_SOCKET(s4)
    addi    a0, s4, QUIC_ACT_ADDR
    addi    a1, s1, C_ADDR
    li      a2, QUIC_ADDR_SIZE
    COPY_BYTES 0, QDG_CALL_FRAME
    sd      s3, QUIC_ACT_COUNT(s4)
    addi    a0, s4, QUIC_ACT_DATA
    addi    a1, sp, (FL + QDG_REQUEST_SIZE + QDG_DATA)
    mv      a2, s3
    COPY_BYTES 0, QDG_CALL_FRAME
    LDX     t0, s1, C_TX_BYTES
    add     t0, t0, s3
    SDX     t0, s1, C_TX_BYTES
    beqz    s5, 1b
    LDX     t0, s1, C_IN_FLIGHT
    LDX     t1, s1, C_CWND
    bltu    t0, t1, 1b
    ld      t0, C_FLAGS(s1)
    li      t1, ~CF_CWND_UNDERUSED
    and     t0, t0, t1
    sd      t0, C_FLAGS(s1)
    j       1b
7:  # Classify an empty build after external send capacity is established.
    ld      t0, C_STATE(s1)
    li      t1, CS_ACTIVE
    bne     t0, t1, 9f
    LDX     t0, s1, (C_SPACES + SPACE_APP * SP_SIZE + SP_FLAGS)
    andi    t0, t0, (SPF_TX | SPF_DISCARDED)
    li      t1, SPF_TX
    bne     t0, t1, 9f
    LDX     t0, s1, C_SENT_COUNT
    LDX     t1, s1, C_SENT_CAP
    bgeu    t0, t1, 9f
    LDX     t0, s1, C_IN_FLIGHT
    LDX     t1, s1, C_CWND
    bgeu    t0, t1, 6f
    # Reuse the request and empty outcome words for the strict query.
    li      t0, 1
    sd      t0, (FL + QDG_MAX)(sp)
    mv      a0, s9
    addi    a1, sp, (FL + QDG_CONN)
    addi    a2, sp, (FL + QDG_MAX)
    addi    a3, sp, (FL + QDG_REQUEST_SIZE + QDG_LEN)
    call    quic_app_pending
    ld      t0, (FL + QDG_REQUEST_SIZE + QDG_LEN)(sp)
    bnez    t0, 5f
    addi    t0, s1, C_SPACES
    li      t1, 3
3:  ld      t2, SP_FLAGS(t0)
    andi    t3, t2, (SPF_TX | SPF_DISCARDED)
    li      t4, SPF_TX
    bne     t3, t4, 4f
    andi    t2, t2, SPF_PROBE
    bnez    t2, 5f
    ld      t2, SP_CTX_SENT(t0)
    ld      t3, SP_CTX_LEN(t0)
    bltu    t2, t3, 5f
4:  addi    t0, t0, SP_SIZE
    addi    t1, t1, -1
    bnez    t1, 3b
    ld      t0, C_FLAGS(s1)
    li      t1, CF_CWND_UNDERUSED
    or      t0, t0, t1
    sd      t0, C_FLAGS(s1)
    j       9f
5:  # Full ordinary admission leaves a build shortage independent of cwnd.
    bnez    s5, 9f
6:  ld      t0, C_FLAGS(s1)
    li      t1, ~CF_CWND_UNDERUSED
    and     t0, t0, t1
    sd      t0, C_FLAGS(s1)
    j       9f
8:  # This also runs after a SEND consumed the last usable credit.
    mv      a0, s1
    addi    a1, s9, ST_NOW
    call    quic_set_loss_timer
9:  li      a0, QUIC_OK
    LEAVE   COPY_LOCALS + 32, QDG_CALL_FRAME
END_FUNCTION quic_conn_output

/*
 * quic_datagram(state, request, scratch, outcome): build a datagram from at
 * most one packet per space, Initial first. Reserve history before building
 * frames and append every protected packet, including non-eliciting packets.
 * A shortage after a successful build returns the prepared datagram prefix.
 */
.set DGM_PACKETS, 0
.set DGM_HISTORY_REQUEST, 3 * PK_SIZE
.set DGM_BUILD, DGM_HISTORY_REQUEST
.set DGM_OUTCOME, DGM_BUILD + QPB_REQUEST_SIZE
.set DGM_FRAME, DGM_OUTCOME + 8
LOCAL_FUNCTION quic_datagram
    ENTER   SPACE_PTR_LOCALS, DGM_FRAME
    ld      s3, QDG_MAX(a1)
    li      t0, MAX_DATAGRAM
    bltu    s3, t0, 10f
    mv      s3, t0
    mv      s9, a0
    ld      t0, QDG_CONN(a1)
    sd      t0, (FL + DGM_HISTORY_REQUEST + QHR_CONN)(sp)
    add     s1, s9, t0
    mv      s10, a2
    sd      a3, (FL + DGM_OUTCOME)(sp)
    addi    s2, a3, QDG_DATA
    mv      s4, s2
    li      s8, 0
    li      s6, 0
    li      s7, 0
    li      s5, 0
1:  li      t0, 3
    bgeu    s5, t0, 3f
    mv      a1, s5
    SPACE_PTR 0, DGM_FRAME
    ld      t0, SP_FLAGS(a0)
    andi    t1, t0, SPF_TX
    beqz    t1, 2f
    andi    t1, t0, SPF_DISCARDED
    bnez    t1, 2f
    sub     t0, s4, s2
    sub     t0, s3, t0                      # room left
    li      t1, 96
    bltu    t0, t1, 3f
    /* A packet builder sees only the committed occupancy of the flight ring. */
    beqz    s8, 12f
    LDX     t1, s1, C_SENT_CAP
    LDX     t2, s1, C_SENT_COUNT
    sub     t1, t1, t2
    bgeu    s8, t1, 3f
12: addi    t0, s6, 1
    sd      t0, (FL + DGM_HISTORY_REQUEST + QHR_SLOTS)(sp)
    mv      a0, s9
    addi    a1, sp, (FL + DGM_HISTORY_REQUEST)
    call    quic_history_reserve
    beqz    a0, 13f
    beqz    s6, 9f
    j       3f
13: sub     t0, s4, s2
    addi    a1, sp, (FL + DGM_BUILD)
    sd      s5, QPB_SPACE(a1)
    sd      t0, QPB_START(a1)
    li      t1, PK_SIZE
    mul     t1, s6, t1
    addi    a3, sp, (FL + DGM_PACKETS)
    add     a3, a3, t1
    mv      a0, s9
    mv      a2, s2
    call    quic_packet_build
    li      t1, PK_SIZE
    mul     t1, s6, t1
    addi    t2, sp, (FL + DGM_PACKETS)
    add     t2, t2, t1
    ld      t3, PK_HEADER(t2)
    ld      t4, PK_PAYLOAD(t2)
    beqz    t4, 2f
    add     t3, t3, t4
    addi    t3, t3, TAG_LEN
    add     s4, s4, t3
    addi    s6, s6, 1
    ld      t0, PK_FLAGS(t2)
    andi    t0, t0, SRF_ELICIT
    snez    t0, t0
    add     s8, s8, t0
    li      t0, SPACE_INITIAL
    bne     s5, t0, 2f
    ld      t0, C_ROLE(s1)
    beqz    t0, 11f
    ld      t0, PK_FLAGS(t2)
    andi    t0, t0, SRF_ELICIT
    beqz    t0, 2f
11: li      s7, 1
2:  addi    s5, s5, 1
    j       1b
3:  beqz    s6, 8f
    beqz    s7, 5f                          # padding: into the last packet
    sub     t0, s4, s2
    li      t1, MAX_DATAGRAM
    bgeu    t0, t1, 5f
    sub     t1, t1, t0                      # bytes to add
    addi    t2, s6, -1
    li      t3, PK_SIZE
    mul     t2, t2, t3
    addi    t3, sp, (FL + DGM_PACKETS)
    add     t2, t3, t2
    addi    a0, s4, -TAG_LEN                # pad before the last tag
    mv      a1, t1
    sd      t1, SC_FRAME(s10)
    sd      t2, (SC_FRAME + 8)(s10)
    ZERO_BYTES 0, DGM_FRAME, 1                       # PADDING frames
    ld      t1, SC_FRAME(s10)
    ld      t2, (SC_FRAME + 8)(s10)
    ld      t5, PK_PAYLOAD(t2)
    add     t5, t5, t1
    sd      t5, PK_PAYLOAD(t2)
    add     s4, s4, t1
    ld      t0, PK_FLAGS(t2)
    ori     t0, t0, SRF_FLIGHT
    sd      t0, PK_FLAGS(t2)
5:  li      s5, 0                           # protect and record each packet
6:  bgeu    s5, s6, 8f
    li      t0, PK_SIZE
    mul     t0, s5, t0
    addi    a0, sp, (FL + DGM_PACKETS)
    add     a0, a0, t0
    mv      s8, a0
    mv      a1, s2
    call    quic_packet_finish
    LDX     t0, s1, C_SENT
    LDX     t1, s1, C_SENT_CAP
    add     t0, s9, t0
    slli    t1, t1, 7
    add     t0, t0, t1                     # history descriptor
    ld      t1, QPH_OFFSET(t0)
    ld      t2, QPH_COUNT(t0)
    add     t1, s9, t1
    li      t3, QPH_ENTRY_SIZE
    mul     t3, t2, t3
    add     t1, t1, t3
    ld      t3, PK_PN(s8)
    ld      t4, ST_NOW(s9)
    ld      t5, PK_SPACE(s8)
    sd      t3, QPH_PN(t1)
    sd      t4, QPH_TIME(t1)
    ld      t6, PK_FLAGS(s8)
    andi    t6, t6, SRF_ELICIT
    xori    t6, t6, SRF_ELICIT
    slli    t6, t6, 2                      # SRF_ELICIT bit 1 -> QPH_NONELICITING bit 3
    or      t5, t5, t6
    sd      t5, QPH_INFO(t1)               # space and provenance, ACKED clear
    addi    t2, t2, 1
    sd      t2, QPH_COUNT(t0)
    addi    s5, s5, 1
    j       6b
8:  sub     t0, s4, s2
    ld      t1, (FL + DGM_OUTCOME)(sp)
    sd      t0, QDG_LEN(t1)
    li      a0, QUIC_OK
    j       9f
10: li      a0, QUIC_BUFFER_TOO_SMALL
9:  LEAVE   SPACE_PTR_LOCALS, DGM_FRAME
END_FUNCTION quic_datagram
    .space  6, 0  # Preserve the linked packet finisher address.

/*
 * quic_packet_finish(packet, datagram): the Length of a long header, then protection,
 * then the record of an ack-eliciting or padded packet. A client drops its
 * Initial keys when it sends its first Handshake packet (RFC 9001 section 4.9.1).
 * s2 the packet, s3 the space record.
 */
LOCAL_FUNCTION quic_packet_finish
    ENTER   SPACE_PTR_LOCALS, 32, 2
    mv      s2, a0
    mv      s4, a1
    ld      a0, PK_LEN_AT(s2)
    beqz    a0, 1f
    ld      t1, PK_PAYLOAD(s2)
    addi    a1, t1, (PN_LEN + TAG_LEN)
    add     a0, a0, s4
    sd      a1, (FL + 0)(sp)
    sd      a0, (FL + 16)(sp)
    addi    a0, sp, (FL + 0)
    addi    a1, sp, (FL + 8)
    call    quic_vput2
    ld      a0, (FL + 16)(sp)
    lbu     a2, (FL + 8)(sp)
    sb      a2, 0(a0)
    lbu     a2, (FL + 9)(sp)
    sb      a2, 1(a0)
1:  ld      a1, PK_SPACE(s2)
    SPACE_PTR 0, 32
    mv      s3, a0
    addi    a0, s3, SP_TX_KEYS
    ld      a1, PK_START(s2)
    add     a1, a1, s4
    ld      a2, PK_HEADER(s2)
    ld      a3, PK_PAYLOAD(s2)
    ld      a4, PK_PN(s2)
    SCR     a5, SC_PKT_WORK
    call    quic_seal
    mv      s4, a0                          # the packet size
    ld      t0, PK_FLAGS(s2)
    andi    t0, t0, SRF_ELICIT
    beqz    t0, 2f
    /* Reuse PK_PAYLOAD and PK_LEN_AT after sealing. */
    mv      t0, s1
    sub     t0, t0, s9
    li      t1, PK_PAYLOAD
    add     a1, s2, t1
    sd      t0, QRS_CONN(a1)
    sd      s4, QRS_BYTES(a1)
    mv      a0, s9
    call    quic_record_sent
    ld      t0, C_FLAGS(s1)
    mv      t1, t0
    ANDV    t1, CF_ELICIT_SENT
    bnez    t1, 2f
    ORV     t0, CF_ELICIT_SENT              # the first ack-eliciting packet since the last one received
    sd      t0, C_FLAGS(s1)
    mv      a0, s1
    addi    a1, s9, ST_NOW
    addi    a2, s9, (ST_CONFIG + QUIC_CFG_KEEP_ALIVE)
    call    quic_idle_reset
2:  ld      t0, PK_SPACE(s2)
    li      t1, SPACE_APP
    bne     t0, t1, 3f
    LDX     t0, s1, C_PHASE_SENT
    addi    t0, t0, 1
    SDX     t0, s1, C_PHASE_SENT
3:  ld      t0, PK_SPACE(s2)
    li      t1, SPACE_HANDSHAKE
    bne     t0, t1, 9f
    ld      t0, C_ROLE(s1)
    bnez    t0, 9f
    INITIAL_REQUEST 32
    call    quic_discard_space
9:  LEAVE   SPACE_PTR_LOCALS, 32, 2
END_FUNCTION quic_packet_finish

/* ---------------------------------------------------------------- Packets */

/*
 * quic_packet_build(state, request, datagram, packet) -> QUIC_OK.
 * Use offsets for the packet start and long header Length field. A zero
 * payload leaves the packet number available for a later send.
 */
LOCAL_FUNCTION quic_packet_build
    ENTER   SPACE_PTR_LOCALS + COPY_LOCALS, 48
    mv      s9, a0
    ld      s1, QPB_CONN(a1)
    add     s1, s1, s9
    ld      s2, QPB_SPACE(a1)
    ld      s3, QPB_START(a1)
    mv      s4, a2
    mv      s5, a3
    SPACE_PTR 0, 48, s2
    mv      s8, a0
    mv      a0, s5
    li      a1, PK_SIZE
    ZERO_BYTES SPACE_PTR_LOCALS, 48
    sd      s3, PK_START(s5)
    add     s3, s3, s4
    sd      s2, PK_SPACE(s5)
    ld      t0, SP_NEXT_PN(s8)
    sd      t0, PK_PN(s5)
    /* The header. */
    li      t0, SPACE_APP
    beq     s2, t0, 2f
    slli    t0, s2, 5                       # Initial or Handshake
    ori     t0, t0, 0xC3
    sb      t0, 0(s3)
    sb      zero, 1(s3)
    sb      zero, 2(s3)
    sb      zero, 3(s3)
    li      t0, 1
    sb      t0, 4(s3)
    ld      a2, (C_RCID + QUIC_CID_LENGTH)(s1)
    sb      a2, 5(s3)
    addi    a0, s3, 6
    addi    a1, s1, (C_RCID + QUIC_CID_ID)
    beqz    a2, 71f
70: lbu     a3, 0(a1)
    sb      a3, 0(a0)
    addi    a1, a1, 1
    addi    a0, a0, 1
    addi    a2, a2, -1
    bnez    a2, 70b
71:
    li      t0, 8
    sb      t0, 0(a0)
    addi    a0, a0, 1
    addi    a1, s1, C_LCID
    li      a2, 8
    beqz    a2, 71f
70: lbu     a3, 0(a1)
    sb      a3, 0(a0)
    addi    a1, a1, 1
    addi    a0, a0, 1
    addi    a2, a2, -1
    bnez    a2, 70b
71:
    mv      s6, a0
    bnez    s2, 1f
    ld      t0, C_ROLE(s1)                  # the token: a client's Retry token, else empty
    ld      a1, C_TOKEN_LEN(s1)
    beqz    t0, 12f
    li      a1, 0
12: mv      a0, s6
    addi    t1, s4, (MAX_DATAGRAM - TAG_LEN - 8)
    sub     t1, t1, s6                      # reserve token width, Length and packet number
    bltu    t1, a1, 9f
    mv      s7, a1
    QUIC_VPUT_WIRE (FL + 0)
    mv      s6, a0
    beqz    s7, 1f
    ld      a1, C_TOKEN(s1)
    add     a1, s9, a1
    mv      a2, s7
    beqz    a2, 71f
70: lbu     a3, 0(a1)
    sb      a3, 0(a0)
    addi    a1, a1, 1
    addi    a0, a0, 1
    addi    a2, a2, -1
    bnez    a2, 70b
71:
    mv      s6, a0
1:  sub     t0, s6, s4
    sd      t0, PK_LEN_AT(s5)
    addi    s6, s6, 2
    j       3f
2:  LDX     t0, s1, C_KEY_PHASE             # short: the key phase, 4-byte number
    slli    t0, t0, 2
    ori     t0, t0, 0x43
    sb      t0, 0(s3)
    ld      a2, (C_RCID + QUIC_CID_LENGTH)(s1)
    addi    a0, s3, 1
    addi    a1, s1, (C_RCID + QUIC_CID_ID)
    beqz    a2, 71f
70: lbu     a3, 0(a1)
    sb      a3, 0(a0)
    addi    a1, a1, 1
    addi    a0, a0, 1
    addi    a2, a2, -1
    bnez    a2, 70b
71:
    mv      s6, a0
3:  ld      t0, PK_PN(s5)
    srli    t1, t0, 24
    sb      t1, 0(s6)
    srli    t1, t0, 16
    sb      t1, 1(s6)
    srli    t1, t0, 8
    sb      t1, 2(s6)
    sb      t0, 3(s6)
    addi    s6, s6, 4
    sub     t0, s6, s3
    sd      t0, PK_HEADER(s5)
    mv      a3, s4
    sub     t0, s1, s9
    sd      t0, (FL + QFO_CONN)(sp)
    sub     t0, s8, s9
    sd      t0, (FL + QFO_SPACE)(sp)
    sub     t0, s6, a3
    sd      t0, (FL + QFO_START)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    mv      a2, s5
    addi    a4, sp, (FL + 24)
    call    quic_frames_out
    ld      t0, (FL + 24)(sp)
    beqz    t0, 9f
    sd      t0, PK_PAYLOAD(s5)
    ld      t0, SP_NEXT_PN(s8)
    addi    t0, t0, 1
    sd      t0, SP_NEXT_PN(s8)
9:  li      a0, 0
    LEAVE   SPACE_PTR_LOCALS + COPY_LOCALS, 48
END_FUNCTION quic_packet_build
    .space  176, 0  /* Keep following linked helpers at their established addresses. */

/*
 * quic_may_elicit(connection, packet_fields, space_flags, needs_ref, allowed)
 * stores the admission Boolean and returns QUIC_OK.
 * The connection remains the first argument for quic_ring_free.
 */
LOCAL_FUNCTION quic_may_elicit
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 48(sp)
    UNWIND_SAVE ra, 48
    UNWIND_END_PROLOGUE
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    sd      a3, 24(sp)
    sd      a4, 32(sp)
    addi    a1, sp, 40
    call    quic_ring_free
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    ld      a2, 16(sp)
    ld      a3, 24(sp)
    ld      a4, 32(sp)
    ld      t0, (PK_NREFS - PK_FLAGS)(a1)
    sltiu   t0, t0, SR_MAX_FRAMES
    ld      t1, 0(a3)
    seqz    t1, t1
    or      t0, t0, t1
    ld      t1, 0(a1)
    andi    t1, t1, SRF_ELICIT
    ld      t2, 0(a2)
    andi    t2, t2, SPF_PROBE
    or      t1, t1, t2
    snez    t1, t1
    LDX     t2, a0, C_IN_FLIGHT
    LDX     t3, a0, C_CWND
    addi    t4, t2, MAX_DATAGRAM
    sltu    t2, t4, t2
    sltu    t3, t3, t4
    or      t2, t2, t3
    xori    t2, t2, 1
    or      t1, t1, t2
    and     t0, t0, t1
    ld      t1, 40(sp)
    and     t0, t0, t1
    sd      t0, 0(a4)
    li      a0, QUIC_OK
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 48(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 64
    UNWIND_FREE 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_may_elicit

/* Adapt the packet builder's context and read the Boolean for the frame gate. */
.macro MAY_ELICIT needs_ref, slot
    li      t0, \needs_ref
    sd      t0, (FL + \slot)(sp)
    mv      a0, s1
    addi    a1, s5, PK_FLAGS
    addi    a2, s8, SP_FLAGS
    addi    a3, sp, (FL + \slot)
    addi    a4, sp, (FL + \slot + 8)
    call    quic_may_elicit
    ld      a0, (FL + \slot + 8)(sp)
.endm

/* quic_elicit(flags): mark the packet ack-eliciting and in flight. */
LOCAL_FUNCTION quic_elicit
    UNWIND_END_PROLOGUE
    ld      t0, 0(a0)
    ori     t0, t0, (SRF_ELICIT | SRF_FLIGHT)
    sd      t0, 0(a0)
    li      a0, QUIC_OK
    ret
END_FUNCTION quic_elicit

/* Append a prepared frame reference to the exclusively borrowed packet. */
LOCAL_FUNCTION quic_add_ref
    UNWIND_END_PROLOGUE
    ld      a2, PK_NREFS(a0)
    slli    a3, a2, 4
    add     a3, a3, a0
    addi    a3, a3, PK_REFS
    ld      a4, 0(a1)
    ld      a5, 8(a1)
    sd      a4, 0(a3)
    sd      a5, 8(a3)
    addi    a2, a2, 1
    sd      a2, PK_NREFS(a0)
    li      a0, 0
    ret
END_FUNCTION quic_add_ref

.macro REF_ARGS
    mv      a0, s5
    addi    a1, sp, (FL + 80)
.endm

.macro ADD_SIMPLE_REF kind, value=zero
    li      t0, \kind
    sd      t0, (FL + 32)(sp)
    sd      \value, (FL + 40)(sp)
    mv      a0, s5
    addi    a1, sp, (FL + 32)
    call    quic_add_ref
.endm

/*
 * quic_frames_out(state, request, packet, datagram, advance) -> status.
 * Request words give the connection and space offsets from state and
 * the first free byte in the datagram. The packet supplies the space ID.
 * ACK; CONNECTION_CLOSE alone when closing; CRYPTO; then in the Application
 * space HANDSHAKE_DONE, PATH_RESPONSE, RETIRE_CONNECTION_ID, MAX_DATA,
 * MAX_STREAMS and the stream frames; PING for a probe or a keep-alive.
 * s2 space, s3 position, s4 end, s5 the packet, s8 the space record.
 */
LOCAL_FUNCTION quic_frames_out
    ENTER   SPACE_PTR_LOCALS + COPY_LOCALS, 96
    mv      s9, a0
    ld      s1, QFO_CONN(a1)
    add     s1, s1, s9
    ld      s8, QFO_SPACE(a1)
    add     s8, s8, s9
    mv      s5, a2
    ld      s2, PK_SPACE(a2)
    ld      s3, QFO_START(a1)
    add     s3, s3, a3
    addi    s4, a3, (MAX_DATAGRAM - TAG_LEN)
    mv      s6, s3
    mv      s7, a4
    ld      t0, C_STATE(s1)                 # closing: CONNECTION_CLOSE alone
    li      t1, CS_CLOSING
    beq     t0, t1, 2f
    /* ACK */
    ld      t0, SP_NRANGES(s8)
    beqz    t0, 3f
    ld      t0, SP_ACK_COUNT(s8)
    ld      t1, SP_FLAGS(s8)
    andi    t1, t1, SPF_ACK_NOW
    bnez    t1, 1f
    beqz    t0, 3f
    li      t1, SPACE_APP
    bne     s2, t1, 1f
    ld      t1, SP_ACK_AT(s8)
    ld      t2, ST_NOW(s9)
    bgeu    t2, t1, 1f
    sub     t0, s1, s9
    sd      t0, FL(sp)
    sd      zero, (FL + 8)(sp)              # delayed ACK heuristic
    mv      a0, s9
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    addi    a3, sp, (FL + 16)
    call    quic_app_pending
    ld      a0, (FL + 16)(sp)
    beqz    a0, 3f
1:  addi    a2, s4, (TAG_LEN - MAX_DATAGRAM)
    sub     t0, s3, a2
    ld      t1, ST_NOW(s9)
    sd      t0, FL(sp)
    sd      t1, (FL + 8)(sp)
    sd      s2, (FL + 16)(sp)
    mv      a0, s8
    addi    a1, sp, FL
    addi    a3, sp, (FL + 24)
    call    quic_ack_frame
    ld      t0, (FL + 24)(sp)
    beqz    t0, 3f
    addi    s3, s4, (TAG_LEN - MAX_DATAGRAM)
    add     s3, s3, t0
    sd      zero, SP_ACK_COUNT(s8)
    li      t0, NONE
    sd      t0, SP_ACK_AT(s8)
    ld      t0, SP_FLAGS(s8)
    andi    t0, t0, ~SPF_ACK_NOW
    sd      t0, SP_FLAGS(s8)
    j       3f
2:  ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_CLOSE_FRAME
    beqz    t0, 90f
    sub     t0, s4, s3
    li      t1, 24
    bltu    t0, t1, 90f
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_APP_CLOSE
    beqz    t0, 21f
    li      t1, SPACE_APP
    bne     s2, t1, 22f
    li      t0, 0x1D                        # the application's close
    j       25f
22: li      t0, 0x1C                        # in Initial and Handshake: APPLICATION_ERROR
    sb      t0, 0(s3)
    li      t0, 0x0C
    sb      t0, 1(s3)
    sb      zero, 2(s3)
    sb      zero, 3(s3)
    addi    s3, s3, 4
    j       23f
21: li      t0, 0x1C
25: sb      t0, 0(s3)
    addi    a0, s3, 1
    ld      a1, C_ERROR(s1)
    QUIC_VPUT_WIRE (FL + 32)
    sb      zero, 0(a0)
    addi    s3, a0, 1
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_APP_CLOSE
    bnez    t0, 23f
    sb      zero, 0(s3)
    addi    s3, s3, 1
23: li      t0, SPACE_APP                   # every space with keys gets one; the flag goes with the last
    beq     s2, t0, 24f
    li      a1, SPACE_APP
    SPACE_PTR 0, 96
    ld      t0, SP_FLAGS(a0)
    andi    t0, t0, SPF_TX
    bnez    t0, 90f
    li      t0, SPACE_HANDSHAKE
    beq     s2, t0, 24f
    li      a1, SPACE_HANDSHAKE
    SPACE_PTR 0, 96
    ld      t0, SP_FLAGS(a0)
    andi    t1, t0, SPF_TX
    beqz    t1, 24f
    andi    t1, t0, SPF_DISCARDED
    beqz    t1, 90f
24: ld      t0, C_FLAGS(s1)
    andi    t0, t0, ~CF_CLOSE_FRAME
    sd      t0, C_FLAGS(s1)
    j       90f
3:  /* CRYPTO */
    ld      t0, SP_CTX_SENT(s8)
    ld      t1, SP_CTX_LEN(s8)
    bgeu    t0, t1, 4f
    MAY_ELICIT 1, 80
    beqz    a0, 4f
    sub     t2, s4, s3
    li      t3, (1 + 8 + 2)                 # type, offset, 2-byte length
    bgeu    t3, t2, 4f
    sub     t2, t2, t3
    ld      t0, SP_CTX_SENT(s8)
    ld      t1, SP_CTX_LEN(s8)
    sub     t3, t1, t0
    bgeu    t2, t3, 31f                     # the bytes that fit
    mv      t3, t2
31: li      t4, 0x06
    sb      t4, 0(s3)
    addi    s3, s3, 1
    sd      t0, (FL + 80)(sp)
    sd      t3, (FL + 88)(sp)
    mv      a0, s3
    mv      a1, t0
    QUIC_VPUT_WIRE (FL + 32)
    ld      a1, (FL + 88)(sp)
    sd      a1, (FL + 0)(sp)
    sd      a0, (FL + 16)(sp)
    addi    a0, sp, (FL + 0)
    addi    a1, sp, (FL + 8)
    call    quic_vput2
    ld      a0, (FL + 16)(sp)
    lbu     a2, (FL + 8)(sp)
    sb      a2, 0(a0)
    lbu     a2, (FL + 9)(sp)
    sb      a2, 1(a0)
    addi    a0, a0, 2
    ld      a1, SP_CTX(s8)
    add     a1, s9, a1
    ld      t0, (FL + 80)(sp)
    ld      t3, (FL + 88)(sp)
    add     a1, a1, t0
    mv      a2, t3
    COPY_BYTES SPACE_PTR_LOCALS, 96
    mv      s3, a0
    ld      t0, (FL + 80)(sp)
    ld      t3, (FL + 88)(sp)
    add     t1, t0, t3
    sd      t1, SP_CTX_SENT(s8)
    li      t1, FR_CRYPTO
    slli    a4, t3, 48
    or      a4, a4, t0
    sd      t1, (FL + 80)(sp)
    sd      a4, (FL + 88)(sp)
    REF_ARGS
    call    quic_add_ref
    addi    a0, s5, PK_FLAGS
    call    quic_elicit
4:  li      t0, SPACE_APP
    bne     s2, t0, 80f
    ld      t0, C_STATE(s1)
    li      t1, CS_ACTIVE
    bne     t0, t1, 80f
    sub     t0, s1, s9
    sd      t0, FL(sp)
    ld      t0, SP_FLAGS(s8)
    sd      t0, (FL + 8)(sp)
    sub     t0, s4, s3
    sd      t0, (FL + 16)(sp)
    andi    t0, s3, 7
    sd      t0, (FL + 24)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    mv      a2, s5
    andi    a3, s3, -8
    addi    a4, sp, (FL + 32)
    call    quic_app_frames
    ld      t0, (FL + 32)(sp)
    add     s3, s3, t0
80: /* PING: a probe, or a keep-alive, with no other ack-eliciting frame */
    ld      t0, PK_FLAGS(s5)
    andi    t0, t0, SRF_ELICIT
    bnez    t0, 85f
    ld      t0, SP_FLAGS(s8)
    andi    t0, t0, SPF_PROBE
    bnez    t0, 81f
    li      t1, SPACE_APP
    bne     s2, t1, 90f
    ld      t0, C_FLAGS(s1)
    ANDV    t0, CF_PING
    beqz    t0, 90f
81: bgeu    s3, s4, 90f
    MAY_ELICIT 0, 80
    beqz    a0, 90f
    li      t0, 0x01
    sb      t0, 0(s3)
    addi    s3, s3, 1
    addi    a0, s5, PK_FLAGS
    call    quic_elicit
    ld      t0, C_FLAGS(s1)
    BICV    t0, CF_PING
    sd      t0, C_FLAGS(s1)
85: ld      t0, SP_FLAGS(s8)                # the probe went
    andi    t0, t0, ~SPF_PROBE
    sd      t0, SP_FLAGS(s8)
90: sub     t0, s3, s6
    sd      t0, 0(s7)
    li      a0, 0
    LEAVE   SPACE_PTR_LOCALS + COPY_LOCALS, 96
END_FUNCTION quic_frames_out
    .space  16, 0  /* Keep following linked helpers at their established addresses. */

/*
 * quic_ack_frame(space, request, packet, next) -> status.
 * The aligned packet prefix ends at the datagram limit minus TAG_LEN.
 * Request words are the packet offset, current time and packet space ID.
 * The offset after an emitted ACK is positive. Zero means deferral.
 */
LOCAL_FUNCTION quic_ack_frame
    ENTER   0, 48, 1
    mv      s1, a2
    mv      s2, a1
    addi    s3, a0, SP_RANGES
    mv      s4, a3
    ld      t0, 0(a1)
    li      t1, (MAX_DATAGRAM - TAG_LEN)
    sub     t1, t1, t0
    li      t2, 40
    bltu    t1, t2, 8f
    ld      s5, SP_NRANGES(a0)
    addi    s5, s5, -1
    addi    t1, t1, -32
    srli    t1, t1, 4
    bgeu    t1, s5, 11f
    mv      s5, t1
11: add     a0, s1, t0
    li      t1, 2
    sb      t1, 0(a0)
    addi    a0, a0, 1
    ld      a1, 8(s3)
    QUIC_VPUT_WIRE (FL + 0)
    li      a1, 0
    ld      t0, 16(s2)
    li      t1, SPACE_APP
    bne     t0, t1, 1f
    ld      t0, 8(s2)
    ld      t1, (SP_RECV_TIME - SP_RANGES)(s3)
    sub     a1, t0, t1
    bgeu    t0, t1, 12f
    li      a1, 0
12: srli    a1, a1, 3
    li      t0, 0x3FFFFFFF
    bgeu    t0, a1, 1f
    mv      a1, t0
1:  QUIC_VPUT_WIRE (FL + 0)
    mv      a1, s5
    QUIC_VPUT_WIRE (FL + 0)
    ld      t0, 0(s3)
    ld      t1, 8(s3)
    sub     a1, t1, t0
    QUIC_VPUT_WIRE (FL + 0)
2:  beqz    s5, 3f
    ld      t0, 0(s3)
    addi    s3, s3, 16
    ld      t1, 0(s3)
    ld      t2, 8(s3)
    sub     a1, t0, t2
    addi    a1, a1, -2
    sub     s6, t2, t1
    QUIC_VPUT_WIRE (FL + 0)
    mv      a1, s6
    QUIC_VPUT_WIRE (FL + 0)
    addi    s5, s5, -1
    j       2b
3:  sub     a0, a0, s1
    j       9f
8:  li      a0, 0
9:  sd      a0, 0(s4)
    li      a0, 0
    LEAVE   0, 48, 1
END_FUNCTION quic_ack_frame

/*
 * quic_app_pending(state, connection_offset, mode, pending) -> QUIC_OK.
 * Mode zero preserves the delayed ACK heuristic. Other modes report
 * Application frame work eligible independent of packet admission.
 */
LOCAL_FUNCTION quic_app_pending
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    add     a1, a0, a1                      # connection
    ld      a2, 0(a2)                       # mode
    beqz    a2, 0f
    ld      t0, C_STATE(a1)
    li      t1, CS_ACTIVE
    bne     t0, t1, 8f
    ld      t0, (C_SPACES + SPACE_APP * SP_SIZE + SP_FLAGS)(a1)
    andi    t0, t0, (SPF_TX | SPF_DISCARDED)
    li      t1, SPF_TX
    bne     t0, t1, 8f
0:  ld      t0, C_FLAGS(a1)
    li      t1, (CF_DONE_FRAME | CF_MAX_DATA | CF_MAX_STREAMS | CF_PING | CF_CHALLENGE)
    and     t0, t0, t1
    bnez    t0, 7f
    ld      t0, C_RETIRE_SEQ(a1)
    li      a4, NONE
    bne     t0, a4, 7f
    ld      t0, ST_STREAM_OFF(a0)
    add     a0, a0, t0                      # stream table
    LDX     t0, a1, C_STREAM_HEAD
    li      a5, S_SIZE
1:  beq     t0, a4, 8f
    mul     t1, t0, a5
    add     t1, a0, t1                      # stream record
    ld      t0, S_NEXT(t1)
    ld      t2, S_ID(t1)
    beq     t2, a4, 1b
    ld      t2, S_FLAGS(t1)
    andi    a6, t2, (SF_RESET_SEND | SF_STOP_SEND)
    bnez    a6, 7f
    beqz    a2, 4f
    li      a6, SF_MSD
    and     a6, t2, a6
    beqz    a6, 2f
    andi    a6, t2, SF_RX_DONE
    beqz    a6, 7f
2:  srli    a6, t2, 11                      # SF_RESET
    andi    a6, a6, 1
    bnez    a6, 1b
    lbu     a6, S_NLOST(t1)
    bnez    a6, 7f
    ld      a6, S_SENT(t1)
    ld      a7, S_WRITTEN(t1)
    beq     a6, a7, 3f
    bltu    a7, a6, 1b
    ld      a7, S_TX_MAX(t1)
    bgeu    a6, a7, 1b
    LDX     a6, a1, C_TX_SENT
    LDX     a7, a1, C_TX_MAX
    bltu    a6, a7, 7f
    j       1b
3:  andi    a6, t2, SF_FIN_LOST
    bnez    a6, 7f
    j       5f
4:  li      a6, (SF_MSD | SF_FIN_LOST)
    and     a6, t2, a6
    bnez    a6, 7f
    lbu     a6, S_NLOST(t1)
    bnez    a6, 7f
    ld      a6, S_SENT(t1)
    ld      a7, S_WRITTEN(t1)
    bltu    a6, a7, 7f
5:  andi    t2, t2, (SF_FIN_WANT | SF_FIN_SENT)
    li      a6, SF_FIN_WANT
    bne     t2, a6, 1b
7:  li      t0, 1
    sd      t0, 0(a3)
    li      a0, QUIC_OK
    ret
8:  sd      zero, 0(a3)
    li      a0, QUIC_OK
    ret
END_FUNCTION quic_app_pending

.macro APP_FIELD field
    LDX     t0, s1, \field
    sd      t0, FL(sp)
    addi    a0, sp, FL
    addi    a1, sp, (FL + 8)
    addi    a2, sp, (FL + 16)
    call    quic_vput
    ld      a1, (FL + 16)(sp)
    addi    a2, sp, (FL + 24)
97: lbu     a3, 0(a2)
    sb      a3, 0(s3)
    addi    a2, a2, 1
    addi    s3, s3, 1
    addi    a1, a1, -1
    bnez    a1, 97b
.endm

/*
 * quic_app_frames(state, request, packet, output, advance) -> QUIC_OK
 * Request words: connection offset, space flags, room, skip.
 * Send pending controls, then visit each stream in connection order.
 */
LOCAL_FUNCTION quic_app_frames
    ENTER   STREAM_PTR_LOCALS, 64
    mv      s9, a0
    mv      s5, a2
    mv      s10, a4
    addi    s8, a1, 8
    ld      t0, 0(a1)
    add     s1, s9, t0
    ld      t0, 24(a1)
    add     s3, a3, t0
    ld      t0, 16(a1)
    add     s4, s3, t0
    mv      s11, s3
    li      t0, 8
    sd      t0, (FL + 8)(sp)
    /* HANDSHAKE_DONE. A one-past-end address of zero still permits the last byte. */
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_DONE_FRAME
    beqz    t0, 1f
    beq     s3, s4, 1f
    MAY_ELICIT 1, 48
    beqz    a0, 1f
    li      t0, 0x1E
    sb      t0, 0(s3)
    addi    s3, s3, 1
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, ~CF_DONE_FRAME
    sd      t0, C_FLAGS(s1)
    ADD_SIMPLE_REF FR_DONE
    addi    a0, s5, PK_FLAGS
    call    quic_elicit
1:  /* PATH_RESPONSE */
    ld      t0, C_FLAGS(s1)
    ANDV    t0, CF_CHALLENGE
    beqz    t0, 2f
    sub     t1, s4, s3
    li      t2, 9
    bltu    t1, t2, 2f
    MAY_ELICIT 0, 48
    beqz    a0, 2f
    li      t0, 0x1B
    sb      t0, 0(s3)
    addi    a0, s3, 1
    ADDX    a1, s1, C_CHALLENGE
    li      a2, 8
26: lbu     a3, 0(a1)
    sb      a3, 0(a0)
    addi    a1, a1, 1
    addi    a0, a0, 1
    addi    a2, a2, -1
    bnez    a2, 26b
    mv      s3, a0
    ld      t0, C_FLAGS(s1)
    BICV    t0, CF_CHALLENGE
    sd      t0, C_FLAGS(s1)
    addi    a0, s5, PK_FLAGS
    call    quic_elicit
2:  /* RETIRE_CONNECTION_ID */
    ld      s6, C_RETIRE_SEQ(s1)
    li      t0, -1
    beq     s6, t0, 3f
    sub     t1, s4, s3
    li      t2, 9
    bltu    t1, t2, 3f
    MAY_ELICIT 1, 48
    beqz    a0, 3f
    li      t0, 0x19
    sb      t0, 0(s3)
    addi    s3, s3, 1
    APP_FIELD C_RETIRE_SEQ
    li      t0, NONE
    sd      t0, C_RETIRE_SEQ(s1)
    ADD_SIMPLE_REF FR_RETIRE, s6
    addi    a0, s5, PK_FLAGS
    call    quic_elicit
3:  /* MAX_DATA */
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_MAX_DATA
    beqz    t0, 4f
    sub     t1, s4, s3
    li      t2, 9
    bltu    t1, t2, 4f
    MAY_ELICIT 1, 48
    beqz    a0, 4f
    li      t0, 0x10
    sb      t0, 0(s3)
    addi    s3, s3, 1
    APP_FIELD C_RX_MAX
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, ~CF_MAX_DATA
    sd      t0, C_FLAGS(s1)
    ADD_SIMPLE_REF FR_MAX_DATA
    addi    a0, s5, PK_FLAGS
    call    quic_elicit
4:  /* MAX_STREAMS */
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_MAX_STREAMS
    beqz    t0, 5f
    sub     t1, s4, s3
    li      t2, 9
    bltu    t1, t2, 5f
    MAY_ELICIT 1, 48
    beqz    a0, 5f
    li      t0, 0x12
    sb      t0, 0(s3)
    addi    s3, s3, 1
    APP_FIELD C_PEER_MAX
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, ~CF_MAX_STREAMS
    sd      t0, C_FLAGS(s1)
    ADD_SIMPLE_REF FR_MAX_STREAMS
    addi    a0, s5, PK_FLAGS
    call    quic_elicit
5:  /* The streams, in list order. */
    LDX     s6, s1, C_STREAM_HEAD
6:  li      t0, -1
    beq     s6, t0, 9f
    mv      a0, s6
    STREAM_PTR 0, 64
    ld      s6, S_NEXT(a0)
    ld      t0, S_ID(a0)
    li      t1, -1
    beq     t0, t1, 6b
    sub     t0, a0, s9
    sd      t0, FL(sp)
    sub     t0, s1, s9
    sd      t0, (FL + 8)(sp)
    ld      t0, SP_FLAGS(s8)
    sd      t0, (FL + 16)(sp)
    sub     t0, s4, s3
    sd      t0, (FL + 24)(sp)
    andi    t0, s3, 7
    sd      t0, (FL + 32)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    mv      a2, s5
    andi    a3, s3, -8
    addi    a4, sp, (FL + 40)
    call    quic_stream_out
    ld      t0, (FL + 40)(sp)
    add     s3, s3, t0
    j       6b
9:  sub     t0, s3, s11
    sd      t0, 0(s10)
    li      a0, QUIC_OK
    LEAVE   STREAM_PTR_LOCALS, 64
END_FUNCTION quic_app_frames
    .space  160, 0  /* Keep following linked helpers at their established addresses. */

/* The gate, varint and control-reference arguments occupy private stack
 * slots. Every varint fits the shared eight-byte staging capacity. */
.macro STREAM_REF kind
    li      t0, \kind
    sd      t0, (FL + 32)(sp)
    sd      s7, (FL + 40)(sp)
    addi    a0, sp, (FL + 32)
    addi    a1, s2, S_GEN
    addi    a2, a0, 8
    mv      a3, s5
    call    quic_stream_ref
.endm

.macro OUT_FIELD field
    ld      t0, \field(s2)
    sd      t0, FL(sp)
    addi    a0, sp, FL
    addi    a1, sp, (FL + 8)
    addi    a2, sp, (FL + 16)
    call    quic_vput
    ld      a1, (FL + 16)(sp)
    addi    a2, sp, (FL + 24)
97: lbu     a3, 0(a2)
    sb      a3, 0(s3)
    addi    a2, a2, 1
    addi    s3, s3, 1
    addi    a1, a1, -1
    bnez    a1, 97b
.endm

/*
 * quic_stream_out(state, request, packet, output, advance) -> QUIC_OK
 * Request words: stream offset, connection offset, space flags, room, skip.
 * Emit control frames, retransmissions and fresh data in order. Publish
 * only the length written at output + skip. s3 cursor, s4 end, s5 packet.
 */
LOCAL_FUNCTION quic_stream_out
    ENTER   0, 80
    mv      s9, a0
    mv      s5, a2
    mv      s10, a4
    addi    s8, a1, 16
    ld      t0, 0(a1)
    add     s2, s9, t0
    ld      s1, 8(a1)
    add     s1, s1, s9
    ld      s3, 32(a1)
    add     s3, s3, a3
    mv      s11, s3
    ld      s4, 24(a1)
    add     s4, s4, s3
    sub     t0, s2, s9
    sd      t0, FL(sp)
    addi    a0, s9, ST_STREAM_OFF
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_stream_index
    ld      s7, (FL + 8)(sp)
    li      t0, 8
    sd      t0, (FL + 8)(sp)
    /* RESET_STREAM: id, our code, the final size (the bytes written) */
    ld      t0, S_FLAGS(s2)
    andi    t0, t0, SF_RESET_SEND
    beqz    t0, 1f
    sub     t1, s4, s3
    li      t2, 25
    bltu    t1, t2, 1f
    MAY_ELICIT 1, 48
    beqz    a0, 1f
    li      t0, 0x04
    sb      t0, 0(s3)
    addi    s3, s3, 1
    OUT_FIELD S_ID
    OUT_FIELD S_APP_CODE
    OUT_FIELD S_SENT
    ld      t0, S_FLAGS(s2)
    andi    t0, t0, ~SF_RESET_SEND
    sd      t0, S_FLAGS(s2)
    STREAM_REF FR_RESET
    addi    a0, s5, PK_FLAGS
    call    quic_elicit
1:  ld      t0, S_FLAGS(s2)                 # STOP_SENDING
    andi    t0, t0, SF_STOP_SEND
    beqz    t0, 2f
    sub     t1, s4, s3
    li      t2, 17
    bltu    t1, t2, 2f
    MAY_ELICIT 1, 48
    beqz    a0, 2f
    li      t0, 0x05
    sb      t0, 0(s3)
    addi    s3, s3, 1
    OUT_FIELD S_ID
    OUT_FIELD S_APP_CODE
    ld      t0, S_FLAGS(s2)
    andi    t0, t0, ~SF_STOP_SEND
    sd      t0, S_FLAGS(s2)
    STREAM_REF FR_STOP
    addi    a0, s5, PK_FLAGS
    call    quic_elicit
2:  ld      t0, S_FLAGS(s2)                 # MAX_STREAM_DATA
    mv      t1, t0
    ANDV    t1, SF_MSD
    beqz    t1, 3f
    andi    t1, t0, SF_RX_DONE
    bnez    t1, 21f
    sub     t1, s4, s3
    li      t2, 17
    bltu    t1, t2, 3f
    MAY_ELICIT 1, 48
    beqz    a0, 3f
    li      t0, 0x11
    sb      t0, 0(s3)
    addi    s3, s3, 1
    OUT_FIELD S_ID
    OUT_FIELD S_RX_MAX
    STREAM_REF FR_MAX_STREAM_DATA
    addi    a0, s5, PK_FLAGS
    call    quic_elicit
21: ld      t0, S_FLAGS(s2)
    BICV    t0, SF_MSD
    sd      t0, S_FLAGS(s2)
3:  ld      t0, S_FLAGS(s2)                 # no data after our reset
    ANDV    t0, SF_RESET
    bnez    t0, 9f
4:  ld      t0, S_NLOST(s2)                 # lost ranges
    andi    t0, t0, 0xFF
    beqz    t0, 5f
    ld      t1, S_LOST(s2)
    ld      t2, (S_LOST + 8)(s2)
    sub     a2, t2, t1
    mv      a0, t1
    li      a1, 0
    li      s6, 0
    j       70f
71: beqz    a0, 9f
    ld      t1, S_LOST(s2)
    ld      t2, (S_LOST + 8)(s2)
    add     t1, t1, a0
    sd      t1, S_LOST(s2)
    bltu    t1, t2, 4b
    addi    a0, s2, S_NLOST
    li      a1, S_LOST_CAP
    sd      zero, FL(sp)
    sd      a1, (FL + 8)(sp)
    addi    a1, sp, FL
    call    quic_ranges_remove
    j       4b
5:  ld      t0, S_FLAGS(s2)                 # a FIN to send again
    andi    t0, t0, SF_FIN_LOST
    beqz    t0, 6f
    ld      t1, S_SENT(s2)
    ld      t2, S_WRITTEN(s2)
    bltu    t1, t2, 6f
    mv      a0, t2
    li      a1, 1
    li      a2, 0
    li      s6, 1
    j       70f
72: ld      t0, S_FLAGS(s2)
    andi    t0, t0, ~SF_FIN_LOST
    sd      t0, S_FLAGS(s2)
6:  ld      t1, S_SENT(s2)                  # new bytes
    ld      t2, S_WRITTEN(s2)
    sub     a2, t2, t1
    ld      t3, S_TX_MAX(s2)
    sub     t4, t3, t1
    bgeu    t3, t1, 63f
    li      t4, 0
63: bgeu    t4, a2, 64f
    mv      a2, t4
64: LDX     t3, s1, C_TX_MAX
    LDX     t5, s1, C_TX_SENT
    sub     t4, t3, t5
    bgeu    t3, t5, 65f
    li      t4, 0
65: bgeu    t4, a2, 66f
    mv      a2, t4
66: ld      t0, S_FLAGS(s2)
    li      a1, 0
    andi    t3, t0, SF_FIN_WANT
    beqz    t3, 61f
    andi    t3, t0, SF_FIN_SENT
    bnez    t3, 61f
    add     t3, t1, a2
    sub     t3, t3, t2
    seqz    a1, t3                          # the FIN goes with the last byte
61: bnez    a1, 62f
    beqz    a2, 9f
62: mv      a0, t1
    li      s6, 2
70: sd      a0, FL(sp)
    sd      a1, (FL + 8)(sp)
    sd      a2, (FL + 16)(sp)
    sd      s7, (FL + 24)(sp)
    sub     t0, s1, s9
    sd      t0, (FL + 32)(sp)
    ld      t0, SP_FLAGS(s8)
    sd      t0, (FL + 40)(sp)
    sub     t0, s4, s3
    sd      t0, (FL + 48)(sp)
    andi    t0, s3, 7
    sd      t0, (FL + 56)(sp)
    mv      a0, s9
    mv      a1, s2
    addi    a2, sp, FL
    mv      a3, s5
    andi    a4, s3, -8
    addi    a5, sp, (FL + 64)
    call    quic_stream_frame
    bnez    a0, 9f
    ld      a1, (FL + 72)(sp)
    beqz    a1, 9f
    add     s3, s3, a1
    ld      a0, (FL + 64)(sp)
    beqz    s6, 71b
    li      t0, 1
    beq     s6, t0, 72b
    ld      a1, (FL + 8)(sp)
    ld      a2, (FL + 16)(sp)
    ld      t1, S_SENT(s2)
    add     t1, t1, a0
    sd      t1, S_SENT(s2)
    LDX     t2, s1, C_TX_SENT
    add     t2, t2, a0
    SDX     t2, s1, C_TX_SENT
    bltu    a0, a2, 9f                      # not all fit: no FIN yet
    beqz    a1, 9f
    ld      t0, S_FLAGS(s2)
    ori     t0, t0, SF_FIN_SENT
    sd      t0, S_FLAGS(s2)
9:  sub     t0, s3, s11
    sd      t0, 0(s10)
    li      a0, 0
    LEAVE   0, 80
END_FUNCTION quic_stream_out
    .space  220, 0  /* Keep following linked helpers at their established addresses. */

/* Append the stream control reference to the exclusively borrowed packet. */
LOCAL_FUNCTION quic_stream_ref
    UNWIND_END_PROLOGUE
    ld      a4, PK_NREFS(a3)
    slli    a5, a4, 4
    add     a5, a5, a3
    addi    a5, a5, PK_REFS
    lbu     a6, 0(a0)
    lhu     a7, 0(a1)
    lwu     t0, 0(a2)
    slli    a7, a7, 16
    or      a6, a6, a7
    slli    t0, t0, 32
    or      a6, a6, t0
    sd      a6, 0(a5)
    sd      zero, 8(a5)
    addi    a4, a4, 1
    sd      a4, PK_NREFS(a3)
    li      a0, QUIC_OK
    ret
END_FUNCTION quic_stream_ref

/* quic_stream_frame(state, stream, request, packet, output, report).
 * Request words are offset, FIN, count, slot, connection offset,
 * space flags, room and initial skip in the aligned output.
 * On status zero the report gives payload bytes and total bytes. */
LOCAL_FUNCTION quic_stream_frame
    ENTER   0, 128
    mv      s9, a0
    mv      s2, a1
    mv      s4, a2
    mv      s5, a3
    mv      s3, a4
    mv      s7, a5
    ld      s1, 32(s4)
    add     s1, s1, s9
    addi    s8, s4, 40
    MAY_ELICIT 1, 112
    beqz    a0, 8f
    ld      t0, 0(s4)
    srli    t0, t0, 48
    bnez    t0, 7f
    ld      t0, 8(s4)
    ld      t1, 16(s4)
    or      t0, t0, t1
    beqz    t0, 8f

    # The two encoded widths determine how much payload can follow.
    li      t0, 8
    sd      t0, FL(sp)
    addi    a0, s2, S_ID
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_vput
    beqz    a0, 97f
    j       7f
97: mv      a0, s4
    addi    a1, sp, FL
    addi    a2, sp, (FL + 24)
    call    quic_vput
    beqz    a0, 97f
    j       7f
97: ld      s6, (FL + 8)(sp)
    ld      t0, (FL + 24)(sp)
    add     s6, s6, t0
    addi    s6, s6, 3
    ld      t0, 48(s4)
    ld      t1, 56(s4)
    bltu    t0, s6, 6f
    sub     t2, t0, s6
    ld      t3, 8(s4)
    ld      s8, 16(s4)
    bgeu    t2, s8, 1f
    beqz    t2, 6f
    mv      s8, t2
    li      t3, 0
1:  sd      t3, (FL + 56)(sp)
    sd      s8, (FL + 40)(sp)
    add     t0, t0, t1
    add     t2, s6, t1
    add     s6, s6, s8
    sd      t0, (FL + 104)(sp)
    sd      t2, (FL + 112)(sp)
    addi    a0, sp, (FL + 40)
    addi    a1, sp, (FL + 48)
    call    quic_vput2
    ld      t0, 0(s4)
    sd      t0, (FL + 80)(sp)
    sd      s8, (FL + 88)(sp)
    ld      t0, ST_SIZE(s9)
    sd      t0, (FL + 96)(sp)
    mv      a0, s2
    mv      a1, s9
    addi    a2, sp, (FL + 80)
    addi    a3, sp, (FL + 96)
    mv      a4, s3
    call    quic_stream_read
    bnez    a0, 7f

    # Publish the header and reference only after queue validation.
    ld      t1, 56(s4)
    add     s3, s3, t1
    ld      t1, (FL + 56)(sp)
    ori     t0, t1, 0x0e
    sb      t0, 0(s3)
    addi    s3, s3, 1
    addi    a1, sp, (FL + 16)
    ld      a2, (FL + 8)(sp)
2:  lbu     a0, 0(a1)
    sb      a0, 0(s3)
    addi    a1, a1, 1
    addi    s3, s3, 1
    addi    a2, a2, -1
    bnez    a2, 2b
    addi    a1, sp, (FL + 32)
    ld      a2, (FL + 24)(sp)
3:  lbu     a0, 0(a1)
    sb      a0, 0(s3)
    addi    a1, a1, 1
    addi    s3, s3, 1
    addi    a2, a2, -1
    bnez    a2, 3b
    lbu     a0, (FL + 48)(sp)
    sb      a0, 0(s3)
    lbu     a0, (FL + 49)(sp)
    sb      a0, 1(s3)
    li      t0, FR_STREAM
    sb      t0, (FL + 64)(sp)
    sb      t1, (FL + 65)(sp)
    lwu     t0, S_GEN(s2)
    sh      t0, (FL + 66)(sp)
    lwu     t0, 24(s4)
    sw      t0, (FL + 68)(sp)
    ld      t0, 0(s4)
    slli    t1, s8, 48
    or      t0, t0, t1
    sd      t0, (FL + 72)(sp)
    mv      a0, s5
    addi    a1, sp, (FL + 64)
    call    quic_add_ref
    addi    a0, s5, PK_FLAGS
    call    quic_elicit
    sd      s8, 0(s7)
    sd      s6, 8(s7)
    j       9f
8:  sd      zero, 0(s7)
    sd      zero, 8(s7)
    li      a0, 0
    j       9f
6:  li      a0, 1
    j       9f
7:  li      a0, 2
9:  LEAVE   0, 128
END_FUNCTION quic_stream_frame
    .space  16, 0  # Keep following linked helpers at their established addresses.

/*
 * Validate the linked send queue against the caller's arena extent. A positive
 * chunk length consumes the logical byte budget, even if it is not copied.
 * See the pointer-buffer contract in docs/reference/packets.md.
 */
LOCAL_FUNCTION quic_stream_read
    UNWIND_END_PROLOGUE
    ld      a5, Q_READ_DST_START(a3)
    ld      t0, Q_READ_DST_EXTENT(a3)
    bltu    t0, a5, 8f
    sub     t0, t0, a5
    ld      a6, Q_READ_COUNT(a2)
    bltu    t0, a6, 8f
    beqz    a6, 9f
    add     a4, a4, a5
    ld      a5, Q_READ_OFFSET(a2)
    ld      a3, Q_READ_ARENA_EXTENT(a3)
    ld      t0, S_WRITTEN(a0)
    srli    t1, t0, 62
    bnez    t1, 7f
    bltu    t0, a5, 7f
    sub     t0, t0, a5
    bltu    t0, a6, 7f
    ld      t1, S_Q_BASE(a0)
    bltu    a5, t1, 7f
    sub     a5, a5, t1
    add     t0, t0, a5                    # retained byte count
    bltu    a3, t0, 7f
    addi    t1, zero, Q_DATA
    bltu    a3, t1, 7f
    sub     a3, a3, t1
    ld      a7, S_Q_HEAD(a0)
    mv      a0, t0
1:  beqz    a7, 6f
    andi    t0, a7, 7
    bnez    t0, 7f
    bltu    a3, a7, 7f
    sub     t0, a3, a7                    # room after the chunk header
    add     t1, a1, a7
    ld      a2, Q_LEN(t1)
    beqz    a2, 7f
    bltu    t0, a2, 7f
    bltu    a0, a2, 7f
    sub     a0, a0, a2
    ld      a7, Q_NEXT(t1)
    bgeu    a5, a2, 5f
    beqz    a6, 1b
    addi    t1, t1, Q_DATA
    add     t1, t1, a5
    sub     a2, a2, a5
2:  lbu     t0, 0(t1)
    sb      t0, 0(a4)
    addi    t1, t1, 1
    addi    a4, a4, 1
    addi    a6, a6, -1
    beqz    a6, 3f
    addi    a2, a2, -1
    bnez    a2, 2b
3:  mv      a5, zero
    j       1b
5:  sub     a5, a5, a2
    j       1b
6:  beqz    a0, 9f
7:  li      a0, QUIC_INVALID_ARGUMENT
    ret
8:  li      a0, QUIC_BUFFER_TOO_SMALL
    ret
9:  li      a0, QUIC_OK
    ret
END_FUNCTION quic_stream_read

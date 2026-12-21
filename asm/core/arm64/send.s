/*
 * Sending (RFC 9000 sections 12, 13, 14 and 17): datagrams of up to three
 * coalesced packets, their frames by priority, the padding of datagrams with
 * Initial packets, packet protection, the records for recovery, the
 * anti-amplification limit and the congestion window.
 * x19 the connection in every function here.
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
    mov     x27, x0
    ldr     x19, [x1]
    add     x19, x27, x19
    mov     x28, x2
1:  ldr     x9, [x19, #C_STATE]
    cmp     x9, #CS_DRAINING
    b.hs    9f
    ldr     x9, [x19, #C_ROLE]
    cbz     x9, 2f
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_VALIDATED
    b.ne    2f
    /* Match recovery's unsigned 128-bit comparison: 3*rx >= tx + MAX_DATAGRAM. */
    ldr     x9, [x19, #C_RX_BYTES]
    mov     x10, #3
    umulh   x11, x9, x10
    mul     x9, x9, x10
    ldr     x10, [x19, #C_TX_BYTES]
    adds    x10, x10, #MAX_DATAGRAM
    adc     x12, xzr, xzr
    cmp     x9, x10
    sbcs    xzr, x11, x12
    b.lo    8f
2:  ldr     x0, [x28, #SC_ACTIONS]
    add     x1, x28, #SC_RESERVE
    add     x2, x28, #SC_ROOM
    bl      quic_room
    ldr     x0, [x28, #SC_ROOM]
    cmp     x0, #(QUIC_ACT_DATA + MAX_DATAGRAM + 8)
    b.lo    9f
    /* Save ordinary congestion admission before the packet builder updates flight. */
    ldr     x9, [x19, #C_CWND]
    ldr     x10, [x19, #C_IN_FLIGHT]
    subs    x9, x9, x10
    mov     x10, #MAX_DATAGRAM
    ccmp    x9, x10, #0, hs
    cset    x23, hs
    sub     x9, x19, x27
    mov     x20, #MAX_DATAGRAM
    stp     x9, x20, [sp]
    mov     x0, x27
    mov     x1, sp
    mov     x2, x28
    add     x3, sp, #QDG_REQUEST_SIZE
    bl      quic_datagram
    cbnz    x0, 9f
    ldr     x21, [sp, #(QDG_REQUEST_SIZE + QDG_LEN)]
    cbz     x21, 7f
    add     x1, x21, #(QUIC_ACT_DATA + 7)
    and     x1, x1, #~7
    mov     x0, #QUIC_ACTION_SEND
    APPEND_ACTION (96 + COPY_LOCALS + QDG_CALL_FRAME), 9f
    mov     x22, x0
    ldr     x9, [x19, #C_SOCKET]
    str     x9, [x22, #QUIC_ACT_SOCKET]
    add     x0, x22, #QUIC_ACT_ADDR
    add     x1, x19, #C_ADDR
    mov     x2, #QUIC_ADDR_SIZE
    COPY_BYTES 0, QDG_CALL_FRAME
    str     x21, [x22, #QUIC_ACT_COUNT]
    add     x0, x22, #QUIC_ACT_DATA
    add     x1, sp, #(QDG_REQUEST_SIZE + QDG_DATA)
    mov     x2, x21
    COPY_BYTES 0, QDG_CALL_FRAME
    ldr     x9, [x19, #C_TX_BYTES]
    add     x9, x9, x21
    str     x9, [x19, #C_TX_BYTES]
    cbz     x23, 1b
    ldr     x9, [x19, #C_IN_FLIGHT]
    ldr     x10, [x19, #C_CWND]
    cmp     x9, x10
    b.lo    1b
    ldr     x9, [x19, #C_FLAGS]
    bic     x9, x9, #CF_CWND_UNDERUSED
    str     x9, [x19, #C_FLAGS]
    b       1b
7:  /* Classify an empty build after external send capacity is established. */
    ldr     x9, [x19, #C_STATE]
    cmp     x9, #CS_ACTIVE
    b.ne    9f
    ldr     x9, [x19, #(C_SPACES + SPACE_APP * SP_SIZE + SP_FLAGS)]
    and     x9, x9, #(SPF_TX | SPF_DISCARDED)
    cmp     x9, #SPF_TX
    b.ne    9f
    ldr     x9, [x19, #C_SENT_COUNT]
    ldr     x10, [x19, #C_SENT_CAP]
    cmp     x9, x10
    b.hs    9f
    ldr     x9, [x19, #C_IN_FLIGHT]
    ldr     x10, [x19, #C_CWND]
    cmp     x9, x10
    b.hs    6f
    /* Reuse the request and empty outcome words for the strict query. */
    mov     x9, #1
    str     x9, [sp, #QDG_MAX]
    mov     x0, x27
    mov     x1, sp
    add     x2, sp, #QDG_MAX
    add     x3, sp, #(QDG_REQUEST_SIZE + QDG_LEN)
    bl      quic_app_pending
    ldr     x9, [sp, #(QDG_REQUEST_SIZE + QDG_LEN)]
    cbnz    x9, 5f
    add     x9, x19, #C_SPACES
    mov     x10, #3
3:  ldr     x11, [x9, #SP_FLAGS]
    and     x12, x11, #(SPF_TX | SPF_DISCARDED)
    cmp     x12, #SPF_TX
    b.ne    4f
    tst     x11, #SPF_PROBE
    b.ne    5f
    ldr     x11, [x9, #SP_CTX_LEN]
    ldr     x12, [x9, #SP_CTX_SENT]
    cmp     x12, x11
    b.lo    5f
4:  add     x9, x9, #SP_SIZE
    subs    x10, x10, #1
    b.ne    3b
    ldr     x9, [x19, #C_FLAGS]
    orr     x9, x9, #CF_CWND_UNDERUSED
    str     x9, [x19, #C_FLAGS]
    b       9f
5:  /* Full ordinary admission leaves a build shortage independent of cwnd. */
    cbnz    x23, 9f
6:  ldr     x9, [x19, #C_FLAGS]
    bic     x9, x9, #CF_CWND_UNDERUSED
    str     x9, [x19, #C_FLAGS]
    b       9f
8:  /* This also runs after a SEND consumed the last usable credit. */
    mov     x0, x19
    add     x1, x27, #ST_NOW
    bl      quic_set_loss_timer
9:  mov     x0, #QUIC_OK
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
    ldr     x21, [x1, #QDG_MAX]
    cmp     x21, #MAX_DATAGRAM
    b.lo    10f
    mov     x27, x0
    ldr     x9, [x1, #QDG_CONN]
    str     x9, [sp, #(DGM_HISTORY_REQUEST + QHR_CONN)]
    add     x19, x27, x9
    mov     x28, x2
    str     x3, [sp, #DGM_OUTCOME]
    add     x20, x3, #QDG_DATA
    mov     x21, #MAX_DATAGRAM
    mov     x22, x20
    mov     x26, #0
    mov     x24, #0
    mov     x25, #0
    mov     x23, #0
1:  cmp     x23, #3
    b.hs    3f
    mov     x1, x23
    SPACE_PTR 0, DGM_FRAME
    ldr     x9, [x0, #SP_FLAGS]
    tst     x9, #SPF_TX
    b.eq    2f
    tst     x9, #SPF_DISCARDED
    b.ne    2f
    sub     x9, x22, x20
    sub     x9, x21, x9                     /* room left */
    cmp     x9, #96
    b.lo    3f
    /* A packet builder sees only the committed occupancy of the flight ring. */
    cbz     x26, 12f
    ldr     x10, [x19, #C_SENT_CAP]
    ldr     x11, [x19, #C_SENT_COUNT]
    sub     x10, x10, x11
    cmp     x26, x10
    b.hs    3f
12: add     x9, x24, #1
    str     x9, [sp, #(DGM_HISTORY_REQUEST + QHR_SLOTS)]
    mov     x0, x27
    add     x1, sp, #DGM_HISTORY_REQUEST
    bl      quic_history_reserve
    cbz     x0, 13f
    cbz     x24, 9f
    b       3f
13: sub     x9, x22, x20
    add     x1, sp, #DGM_BUILD
    stp     x23, x9, [x1, #QPB_SPACE]
    mov     x10, #PK_SIZE
    mov     x11, sp
    madd    x3, x24, x10, x11
    mov     x0, x27
    mov     x2, x20
    bl      quic_packet_build
    mov     x10, #PK_SIZE
    mov     x11, sp
    madd    x11, x24, x10, x11
    ldp     x12, x13, [x11, #PK_HEADER]
    cbz     x13, 2f
    add     x12, x12, x13
    add     x12, x12, #TAG_LEN
    add     x22, x22, x12
    add     x24, x24, #1
    ldr     x9, [x11, #PK_FLAGS]
    tst     x9, #SRF_ELICIT
    cinc    x26, x26, ne
    cmp     x23, #SPACE_INITIAL
    b.ne    2f
    ldr     x9, [x19, #C_ROLE]
    cbz     x9, 11f
    ldr     x9, [x11, #PK_FLAGS]
    tst     x9, #SRF_ELICIT
    b.eq    2f
11: mov     x25, #1
2:  add     x23, x23, #1
    b       1b
3:  cbz     x24, 8f
    cbz     x25, 5f                         /* padding: into the last packet */
    sub     x9, x22, x20
    mov     x10, #MAX_DATAGRAM
    cmp     x9, x10
    b.hs    5f
    sub     x10, x10, x9                    /* bytes to add */
    sub     x11, x24, #1
    mov     x12, #PK_SIZE
    mov     x13, sp
    madd    x11, x11, x12, x13
    ldr     x12, [x11, #PK_START]
    ldp     x13, x14, [x11, #PK_HEADER]
    add     x0, x20, x12
    add     x0, x0, x13
    add     x0, x0, x14
    mov     x1, x10
    stp     x10, x11, [x28, #(SC_FRAME + 0)]
    ZERO_BYTES 0, DGM_FRAME, 1                       /* PADDING frames */
    ldp     x10, x11, [x28, #(SC_FRAME + 0)]
    ldr     x14, [x11, #PK_PAYLOAD]
    add     x14, x14, x10
    str     x14, [x11, #PK_PAYLOAD]
    add     x22, x22, x10
    ldr     x9, [x11, #PK_FLAGS]
    orr     x9, x9, #SRF_FLIGHT
    str     x9, [x11, #PK_FLAGS]
5:  mov     x23, #0                         /* protect and record each packet */
6:  cmp     x23, x24
    b.hs    8f
    mov     x9, #PK_SIZE
    mov     x10, sp
    madd    x0, x23, x9, x10
    mov     x26, x0
    mov     x1, x20
    bl      quic_packet_finish
    ldr     x9, [x19, #C_SENT]
    ldr     x10, [x19, #C_SENT_CAP]
    add     x9, x27, x9
    add     x9, x9, x10, lsl #7             /* history descriptor */
    ldr     x10, [x9, #QPH_OFFSET]
    ldr     x11, [x9, #QPH_COUNT]
    add     x10, x27, x10
    mov     x12, #QPH_ENTRY_SIZE
    madd    x10, x11, x12, x10
    ldr     x12, [x26, #PK_PN]
    ldr     x13, [x27, #ST_NOW]
    ldr     x14, [x26, #PK_SPACE]
    ldr     x15, [x26, #PK_FLAGS]
    and     x15, x15, #SRF_ELICIT
    eor     x15, x15, #SRF_ELICIT
    orr     x14, x14, x15, lsl #2          /* SRF_ELICIT bit 1 -> QPH_NONELICITING bit 3 */
    stp     x12, x13, [x10, #QPH_PN]
    str     x14, [x10, #QPH_INFO]           /* space and provenance, ACKED clear */
    add     x11, x11, #1
    str     x11, [x9, #QPH_COUNT]
    add     x23, x23, #1
    b       6b
8:  sub     x9, x22, x20
    ldr     x10, [sp, #DGM_OUTCOME]
    str     x9, [x10, #QDG_LEN]
    mov     x0, #QUIC_OK
    b       9f
10: mov     x0, #QUIC_BUFFER_TOO_SMALL
9:  LEAVE   SPACE_PTR_LOCALS, DGM_FRAME
END_FUNCTION quic_datagram

/*
 * quic_packet_finish(packet, datagram): the Length of a long header, then protection,
 * then the record of an ack-eliciting or padded packet. A client drops its
 * Initial keys when it sends its first Handshake packet (RFC 9001 section 4.9.1).
 * x20 the packet, x21 the space record.
 */
LOCAL_FUNCTION quic_packet_finish
    ENTER   SPACE_PTR_LOCALS, 32
    mov     x20, x0
    mov     x22, x1
    ldr     x9, [x20, #PK_LEN_AT]
    cbz     x9, 1f
    ldr     x10, [x20, #PK_PAYLOAD]
    add     x1, x10, #(PN_LEN + TAG_LEN)
    add     x0, x22, x9
    str     x1, [sp, #0]
    str     x0, [sp, #16]
    add     x0, sp, #0
    add     x1, sp, #8
    bl      quic_vput2
    ldr     x0, [sp, #16]
    ldrb    w2, [sp, #8]
    strb    w2, [x0]
    ldrb    w2, [sp, #9]
    strb    w2, [x0, #1]
1:  ldr     x1, [x20, #PK_SPACE]
    SPACE_PTR 0, 32
    mov     x21, x0
    add     x0, x21, #SP_TX_KEYS
    ldp     x1, x2, [x20, #PK_START]
    add     x1, x22, x1
    ldr     x3, [x20, #PK_PAYLOAD]
    ldr     x4, [x20, #PK_PN]
    add     x5, x28, #SC_PKT_WORK
    bl      quic_seal
    mov     x22, x0                         /* the packet size */
    ldr     x9, [x20, #PK_FLAGS]
    tst     x9, #SRF_ELICIT
    b.eq    2f
    /* Reuse PK_PAYLOAD and PK_LEN_AT after sealing. */
    sub     x9, x19, x27
    mov     x1, x20
    add     x1, x1, #PK_PAYLOAD
    str     x9, [x1, #QRS_CONN]
    str     x22, [x1, #QRS_BYTES]
    mov     x0, x27
    bl      quic_record_sent
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_ELICIT_SENT
    b.ne    2f
    orr     x9, x9, #CF_ELICIT_SENT         /* the first ack-eliciting packet since the last one received */
    str     x9, [x19, #C_FLAGS]
    mov     x0, x19
    add     x1, x27, #ST_NOW
    add     x2, x27, #(ST_CONFIG + QUIC_CFG_KEEP_ALIVE)
    bl      quic_idle_reset
2:  ldr     x9, [x20, #PK_SPACE]
    cmp     x9, #SPACE_APP
    b.ne    3f
    ldr     x9, [x19, #C_PHASE_SENT]
    add     x9, x9, #1
    str     x9, [x19, #C_PHASE_SENT]
3:  ldr     x9, [x20, #PK_SPACE]
    cmp     x9, #SPACE_HANDSHAKE
    b.ne    9f
    ldr     x9, [x19, #C_ROLE]
    cbnz    x9, 9f
    INITIAL_REQUEST 32
    bl      quic_discard_space
9:  LEAVE   SPACE_PTR_LOCALS, 32
END_FUNCTION quic_packet_finish

/* ---------------------------------------------------------------- Packets */

/*
 * quic_packet_build(state, request, datagram, packet) -> QUIC_OK.
 * Use offsets for the packet start and long header Length field. A zero
 * payload leaves the packet number available for a later send.
 */
LOCAL_FUNCTION quic_packet_build
    ENTER   SPACE_PTR_LOCALS + COPY_LOCALS, 48
    mov     x27, x0
    ldr     x19, [x1, #QPB_CONN]
    add     x19, x27, x19
    ldr     x20, [x1, #QPB_SPACE]
    ldr     x21, [x1, #QPB_START]
    mov     x22, x2
    mov     x23, x3
    SPACE_PTR 0, 48, x20
    mov     x26, x0
    mov     x0, x23
    mov     x1, #PK_SIZE
    ZERO_BYTES SPACE_PTR_LOCALS, 48
    str     x21, [x23, #PK_START]
    add     x21, x22, x21
    str     x20, [x23, #PK_SPACE]
    ldr     x9, [x26, #SP_NEXT_PN]
    str     x9, [x23, #PK_PN]
    /* The header. */
    mov     x24, x21
    cmp     x20, #SPACE_APP
    b.eq    2f
    mov     w9, #0xC3                       /* long: Initial (type 0) or Handshake (type 2), 4-byte number */
    orr     w9, w9, w20, lsl #5
    str     w9, [x24], #4
    mov     w9, #1
    strb    w9, [x24], #1
    ldr     x2, [x19, #(C_RCID + QUIC_CID_LENGTH)]
    strb    w2, [x24], #1
    mov     x0, x24
    add     x1, x19, #(C_RCID + QUIC_CID_ID)
    cbz     x2, 71f
70: ldrb    w3, [x1], #1
    strb    w3, [x0], #1
    subs    x2, x2, #1
    b.ne    70b
71:
    mov     w9, #8
    strb    w9, [x0], #1
    ldr     x9, [x19, #C_LCID]
    str     x9, [x0], #8
    mov     x24, x0
    cbnz    x20, 1f
    ldr     x9, [x19, #C_ROLE]              /* the token: a client's Retry token, else empty */
    ldr     x1, [x19, #C_TOKEN_LEN]
    cmp     x9, #0
    csel    x1, x1, xzr, eq
    mov     x0, x24
    add     x10, x22, #(MAX_DATAGRAM - TAG_LEN - 8)
    sub     x10, x10, x24                   /* reserve token width, Length and packet number */
    cmp     x1, x10
    b.hi    8f
    mov     x25, x1
    QUIC_VPUT_WIRE 0
    mov     x24, x0
    cbz     x25, 1f
    ldr     x1, [x19, #C_TOKEN]
    add     x1, x27, x1
    mov     x2, x25
    cbz     x2, 71f
70: ldrb    w3, [x1], #1
    strb    w3, [x0], #1
    subs    x2, x2, #1
    b.ne    70b
71:
    mov     x24, x0
1:  sub     x9, x24, x22
    str     x9, [x23, #PK_LEN_AT]
    add     x24, x24, #2
    b       3f
2:  ldr     x9, [x19, #C_KEY_PHASE]         /* short: the key phase, 4-byte number */
    mov     w10, #0x43
    orr     w10, w10, w9, lsl #2
    strb    w10, [x24], #1
    ldr     x2, [x19, #(C_RCID + QUIC_CID_LENGTH)]
    mov     x0, x24
    add     x1, x19, #(C_RCID + QUIC_CID_ID)
    cbz     x2, 71f
70: ldrb    w3, [x1], #1
    strb    w3, [x0], #1
    subs    x2, x2, #1
    b.ne    70b
71:
    mov     x24, x0
3:  ldr     x9, [x23, #PK_PN]
    rev     w9, w9
    str     w9, [x24], #4
    sub     x9, x24, x21
    str     x9, [x23, #PK_HEADER]
    mov     x3, x22
    sub     x9, x19, x27
    sub     x10, x26, x27
    stp     x9, x10, [sp, #QFO_CONN]
    sub     x9, x24, x3
    str     x9, [sp, #QFO_START]
    mov     x0, x27
    mov     x1, sp
    mov     x2, x23
    add     x4, sp, #24
    bl      quic_frames_out
    ldr     x9, [sp, #24]
    cbz     x9, 8f
    str     x9, [x23, #PK_PAYLOAD]
    ldr     x9, [x26, #SP_NEXT_PN]
    add     x9, x9, #1
    str     x9, [x26, #SP_NEXT_PN]
8:  mov     x0, #0
    LEAVE   SPACE_PTR_LOCALS + COPY_LOCALS, 48
END_FUNCTION quic_packet_build
    .space  176, 0  /* Keep following linked helpers at their established addresses. */

/*
 * quic_may_elicit(connection, packet_fields, space_flags, needs_ref, allowed)
 * stores the admission Boolean and returns QUIC_OK.
 * The connection remains the first argument for quic_ring_free.
 */
LOCAL_FUNCTION quic_may_elicit
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    stp     x2, x3, [sp, #32]
    str     x4, [sp, #48]
    add     x1, sp, #56
    bl      quic_ring_free
    ldp     x0, x1, [sp, #16]
    ldp     x2, x3, [sp, #32]
    ldr     x4, [sp, #48]
    ldp     x9, x10, [x1]
    ldr     x11, [x2]
    ldr     x12, [x3]
    cmp     x10, #SR_MAX_FRAMES
    cset    x10, lo
    cmp     x12, #0
    cset    x12, eq
    orr     x10, x10, x12
    tst     x9, #SRF_ELICIT
    cset    x9, ne
    tst     x11, #SPF_PROBE
    cset    x11, ne
    orr     x9, x9, x11
    ldr     x11, [x0, #C_IN_FLIGHT]
    ldr     x12, [x0, #C_CWND]
    adds    x11, x11, #MAX_DATAGRAM
    cset    x13, cc
    cmp     x11, x12
    cset    x11, ls
    and     x11, x11, x13
    orr     x9, x9, x11
    and     x9, x9, x10
    ldr     x10, [sp, #56]
    and     x9, x9, x10
    str     x9, [x4]
    mov     x0, #QUIC_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_may_elicit

/* Adapt the packet builder's context and read the Boolean for the frame gate. */
.macro MAY_ELICIT needs_ref, slot
    mov     x9, #\needs_ref
    str     x9, [sp, #\slot]
    mov     x0, x19
    add     x1, x23, #PK_FLAGS
    add     x2, x26, #SP_FLAGS
    add     x3, sp, #\slot
    add     x4, sp, #(\slot + 8)
    bl      quic_may_elicit
    ldr     x0, [sp, #(\slot + 8)]
.endm

/* quic_elicit(flags): mark the packet ack-eliciting and in flight. */
LOCAL_FUNCTION quic_elicit
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    orr     x9, x9, #(SRF_ELICIT | SRF_FLIGHT)
    str     x9, [x0]
    mov     x0, #QUIC_OK
    ret
END_FUNCTION quic_elicit

/* Append a prepared frame reference to the exclusively borrowed packet. */
LOCAL_FUNCTION quic_add_ref
    UNWIND_END_PROLOGUE
    ldr     x2, [x0, #PK_NREFS]
    add     x3, x0, #PK_REFS
    add     x3, x3, x2, lsl #4
    ldr     x4, [x1]
    ldr     x5, [x1, #8]
    str     x4, [x3]
    str     x5, [x3, #8]
    add     x2, x2, #1
    str     x2, [x0, #PK_NREFS]
    mov     x0, #0
    ret
END_FUNCTION quic_add_ref

.macro REF_ARGS
    mov     x0, x23
    add     x1, sp, #80
.endm

.macro ADD_SIMPLE_REF kind, value=xzr
    mov     x9, #\kind
    stp     x9, \value, [sp, #32]
    mov     x0, x23
    add     x1, sp, #32
    bl      quic_add_ref
.endm

/*
 * quic_frames_out(state, request, packet, datagram, advance) -> status.
 * Request words give the connection and space offsets from state and
 * the first free byte in the datagram. The packet supplies the space ID.
 * ACK; CONNECTION_CLOSE alone when closing; CRYPTO; then in the Application
 * space HANDSHAKE_DONE, PATH_RESPONSE, RETIRE_CONNECTION_ID, MAX_DATA,
 * MAX_STREAMS and the stream frames; PING for a probe or a keep-alive.
 * x20 space, x21 position, x22 end, x23 the packet, x26 the space record.
 */
LOCAL_FUNCTION quic_frames_out
    ENTER   SPACE_PTR_LOCALS + COPY_LOCALS, 96
    mov     x27, x0
    ldp     x19, x26, [x1, #QFO_CONN]
    add     x19, x27, x19
    add     x26, x27, x26
    mov     x23, x2
    ldr     x20, [x2, #PK_SPACE]
    ldr     x9, [x1, #QFO_START]
    add     x21, x3, x9
    add     x22, x3, #(MAX_DATAGRAM - TAG_LEN)
    mov     x24, x21
    mov     x25, x4
    ldr     x9, [x19, #C_STATE]             /* closing: CONNECTION_CLOSE alone */
    cmp     x9, #CS_CLOSING
    b.eq    2f
    /* ACK */
    ldr     x9, [x26, #SP_NRANGES]
    cbz     x9, 3f
    ldr     x9, [x26, #SP_ACK_COUNT]
    ldr     x10, [x26, #SP_FLAGS]
    tst     x10, #SPF_ACK_NOW
    b.ne    1f
    cbz     x9, 3f
    cmp     x20, #SPACE_APP
    b.ne    1f
    ldr     x10, [x26, #SP_ACK_AT]
    ldr     x11, [x27, #ST_NOW]
    cmp     x11, x10
    b.hs    1f
    sub     x9, x19, x27
    stp     x9, xzr, [sp, #0]              /* connection offset and delayed ACK mode */
    mov     x0, x27
    add     x1, sp, #0
    add     x2, sp, #8
    add     x3, sp, #16
    bl      quic_app_pending
    ldr     x0, [sp, #16]
    cbz     x0, 3f
1:  sub     x2, x22, #(MAX_DATAGRAM - TAG_LEN)
    sub     x9, x21, x2
    ldr     x10, [x27, #ST_NOW]
    stp     x9, x10, [sp]
    str     x20, [sp, #16]
    mov     x0, x26
    mov     x1, sp
    add     x3, sp, #24
    bl      quic_ack_frame
    ldr     x9, [sp, #24]
    cbz     x9, 3f
    sub     x21, x22, #(MAX_DATAGRAM - TAG_LEN)
    add     x21, x21, x9
    str     xzr, [x26, #SP_ACK_COUNT]
    mov     x9, #NONE
    str     x9, [x26, #SP_ACK_AT]
    ldr     x9, [x26, #SP_FLAGS]
    bic     x9, x9, #SPF_ACK_NOW
    str     x9, [x26, #SP_FLAGS]
    b       3f
2:  ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_CLOSE_FRAME
    b.eq    90f
    sub     x10, x22, x21
    cmp     x10, #24
    b.lo    90f
    tst     x9, #CF_APP_CLOSE
    b.eq    21f
    cmp     x20, #SPACE_APP
    b.ne    22f
    mov     w9, #0x1D                       /* the application's close */
    b       25f
22: mov     w9, #0x1C                       /* in Initial and Handshake: APPLICATION_ERROR */
    strb    w9, [x21], #1
    mov     w9, #0x0C
    strb    w9, [x21], #1
    strb    wzr, [x21], #1
    strb    wzr, [x21], #1
    b       23f
21: mov     w9, #0x1C
25: strb    w9, [x21], #1
    mov     x0, x21
    ldr     x1, [x19, #C_ERROR]
    QUIC_VPUT_WIRE 32
    strb    wzr, [x0], #1
    mov     x21, x0
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_APP_CLOSE
    b.ne    23f
    strb    wzr, [x21], #1
23: cmp     x20, #SPACE_APP                 /* every space with keys gets one; the flag goes with the last */
    b.eq    24f
    mov     x1, #SPACE_APP
    SPACE_PTR 0, 96
    ldr     x9, [x0, #SP_FLAGS]
    tst     x9, #SPF_TX
    b.ne    90f
    cmp     x20, #SPACE_HANDSHAKE
    b.eq    24f
    mov     x1, #SPACE_HANDSHAKE
    SPACE_PTR 0, 96
    ldr     x9, [x0, #SP_FLAGS]
    tst     x9, #SPF_TX
    b.eq    24f
    tst     x9, #SPF_DISCARDED
    b.eq    90f
24: ldr     x9, [x19, #C_FLAGS]
    bic     x9, x9, #CF_CLOSE_FRAME
    str     x9, [x19, #C_FLAGS]
    b       90f
3:  /* CRYPTO */
    ldr     x9, [x26, #SP_CTX_SENT]
    ldr     x10, [x26, #SP_CTX_LEN]
    cmp     x9, x10
    b.hs    4f
    MAY_ELICIT 1, 80
    cbz     x0, 4f
    sub     x11, x22, x21
    subs    x11, x11, #(1 + 8 + 2)          /* type, offset, 2-byte length */
    b.ls    4f
    ldr     x9, [x26, #SP_CTX_SENT]
    ldr     x10, [x26, #SP_CTX_LEN]
    sub     x12, x10, x9
    cmp     x12, x11
    csel    x12, x12, x11, ls               /* the bytes that fit */
    mov     w13, #0x06
    strb    w13, [x21], #1
    stp     x9, x12, [sp, #80]
    mov     x0, x21
    mov     x1, x9
    QUIC_VPUT_WIRE 32
    ldp     x9, x12, [sp, #80]
    mov     x1, x12
    str     x1, [sp, #0]
    str     x0, [sp, #16]
    add     x0, sp, #0
    add     x1, sp, #8
    bl      quic_vput2
    ldr     x0, [sp, #16]
    ldrb    w2, [sp, #8]
    strb    w2, [x0]
    ldrb    w2, [sp, #9]
    strb    w2, [x0, #1]
    add     x0, x0, #2
    ldr     x1, [x26, #SP_CTX]
    add     x1, x27, x1
    ldp     x9, x12, [sp, #80]
    add     x1, x1, x9
    mov     x2, x12
    COPY_BYTES SPACE_PTR_LOCALS, 96
    mov     x21, x0
    ldp     x9, x12, [sp, #80]
    add     x10, x9, x12
    str     x10, [x26, #SP_CTX_SENT]
    mov     x0, #FR_CRYPTO
    orr     x4, x9, x12, lsl #48
    stp     x0, x4, [sp, #80]
    REF_ARGS
    bl      quic_add_ref
    add     x0, x23, #PK_FLAGS
    bl      quic_elicit
4:  cmp     x20, #SPACE_APP
    b.ne    80f
    ldr     x9, [x19, #C_STATE]
    cmp     x9, #CS_ACTIVE
    b.ne    80f
    sub     x9, x19, x27
    ldr     x10, [x26, #SP_FLAGS]
    stp     x9, x10, [sp]
    sub     x9, x22, x21
    and     x10, x21, #7
    stp     x9, x10, [sp, #16]
    mov     x0, x27
    mov     x1, sp
    mov     x2, x23
    and     x3, x21, #-8
    add     x4, sp, #32
    bl      quic_app_frames
    ldr     x9, [sp, #32]
    add     x21, x21, x9
80: /* PING: a probe, or a keep-alive, with no other ack-eliciting frame */
    ldr     x9, [x23, #PK_FLAGS]
    tst     x9, #SRF_ELICIT
    b.ne    85f
    ldr     x9, [x26, #SP_FLAGS]
    tst     x9, #SPF_PROBE
    b.ne    81f
    cmp     x20, #SPACE_APP
    b.ne    90f
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_PING
    b.eq    90f
81: cmp     x21, x22
    b.hs    90f
    MAY_ELICIT 0, 80
    cbz     x0, 90f
    mov     w9, #0x01
    strb    w9, [x21], #1
    add     x0, x23, #PK_FLAGS
    bl      quic_elicit
    ldr     x9, [x19, #C_FLAGS]
    bic     x9, x9, #CF_PING
    str     x9, [x19, #C_FLAGS]
85: ldr     x9, [x26, #SP_FLAGS]            /* the probe went */
    bic     x9, x9, #SPF_PROBE
    str     x9, [x26, #SP_FLAGS]
90: sub     x9, x21, x24
    str     x9, [x25]
    mov     x0, #0
    LEAVE   SPACE_PTR_LOCALS + COPY_LOCALS, 96
END_FUNCTION quic_frames_out

/*
 * quic_ack_frame(space, request, packet, next) -> status.
 * The aligned packet prefix ends at the datagram limit minus TAG_LEN.
 * Request words are the packet offset, current time and packet space ID.
 * The offset after an emitted ACK is positive. Zero means deferral.
 */
LOCAL_FUNCTION quic_ack_frame
    ENTER   0, 48, 1
    mov     x19, x2                         /* packet */
    mov     x20, x1                         /* request */
    add     x21, x0, #SP_RANGES
    mov     x22, x3                         /* next */
    ldr     x9, [x1]
    mov     x10, #(MAX_DATAGRAM - TAG_LEN)
    sub     x10, x10, x9
    cmp     x10, #40
    b.lo    8f
    ldr     x23, [x0, #SP_NRANGES]
    sub     x23, x23, #1
    sub     x10, x10, #32
    lsr     x10, x10, #4
    cmp     x23, x10
    csel    x23, x23, x10, ls               /* additional range count */
    add     x0, x19, x9
    mov     w10, #2
    strb    w10, [x0], #1
    ldr     x1, [x21, #8]
    QUIC_VPUT_WIRE 0
    mov     x1, #0
    ldr     x9, [x20, #16]
    cmp     x9, #SPACE_APP
    b.ne    1f
    ldr     x9, [x20, #8]
    ldur    x10, [x21, #(SP_RECV_TIME - SP_RANGES)]
    subs    x1, x9, x10
    csel    x1, xzr, x1, lo
    lsr     x1, x1, #3
    mov     x9, #0x3FFFFFFF
    cmp     x1, x9
    csel    x1, x1, x9, ls
1:  QUIC_VPUT_WIRE 0
    mov     x1, x23
    QUIC_VPUT_WIRE 0
    ldp     x9, x10, [x21]
    sub     x1, x10, x9
    QUIC_VPUT_WIRE 0
2:  cbz     x23, 3f
    ldr     x9, [x21], #16
    ldp     x10, x11, [x21]
    sub     x1, x9, x11
    sub     x1, x1, #2
    sub     x24, x11, x10
    QUIC_VPUT_WIRE 0
    mov     x1, x24
    QUIC_VPUT_WIRE 0
    sub     x23, x23, #1
    b       2b
3:  sub     x0, x0, x19
    b       9f
8:  mov     x0, #0
9:  str     x0, [x22]
    mov     x0, #0
    LEAVE   0, 48, 1
END_FUNCTION quic_ack_frame

/*
 * quic_app_pending(state, connection_offset, mode, pending) -> QUIC_OK.
 * Mode zero preserves the delayed ACK heuristic. Other modes report
 * Application frame work eligible independent of packet admission.
 */
LOCAL_FUNCTION quic_app_pending
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    add     x1, x0, x1                      /* connection */
    ldr     x2, [x2]                         /* mode */
    cbz     x2, 0f
    ldr     x9, [x1, #C_STATE]
    cmp     x9, #CS_ACTIVE
    b.ne    8f
    ldr     x9, [x1, #(C_SPACES + SPACE_APP * SP_SIZE + SP_FLAGS)]
    and     x9, x9, #(SPF_TX | SPF_DISCARDED)
    cmp     x9, #SPF_TX
    b.ne    8f
0:  ldr     x9, [x1, #C_FLAGS]
    mov     x10, #(CF_DONE_FRAME | CF_MAX_DATA | CF_MAX_STREAMS | CF_PING | CF_CHALLENGE)
    tst     x9, x10
    b.ne    7f
    ldr     x9, [x1, #C_RETIRE_SEQ]
    cmn     x9, #1
    b.ne    7f
    ldr     x9, [x0, #ST_STREAM_OFF]
    add     x0, x0, x9                     /* stream table */
    ldr     x9, [x1, #C_STREAM_HEAD]
    mov     x4, #S_SIZE
1:  cmn     x9, #1
    b.eq    8f
    madd    x10, x9, x4, x0                /* stream record */
    ldr     x9, [x10, #S_NEXT]
    ldr     x11, [x10, #S_ID]
    cmn     x11, #1
    b.eq    1b
    ldr     x11, [x10, #S_FLAGS]
    tst     x11, #(SF_RESET_SEND | SF_STOP_SEND)
    b.ne    7f
    cbz     x2, 4f
    tbz     x11, #12, 2f                   /* SF_MSD */
    tbz     x11, #8, 7f                    /* SF_RX_DONE */
2:  tbnz    x11, #11, 1b                   /* SF_RESET */
    ldrb    w12, [x10, #S_NLOST]
    cbnz    w12, 7f
    ldr     x12, [x10, #S_SENT]
    ldr     x13, [x10, #S_WRITTEN]
    cmp     x12, x13
    b.eq    3f
    b.hi    1b
    ldr     x13, [x10, #S_TX_MAX]
    cmp     x12, x13
    b.hs    1b
    ldr     x12, [x1, #C_TX_SENT]
    ldr     x13, [x1, #C_TX_MAX]
    cmp     x12, x13
    b.lo    7f
    b       1b
3:  tbnz    x11, #7, 7f                    /* SF_FIN_LOST */
    b       5f
4:  mov     x12, #(SF_MSD | SF_FIN_LOST)
    tst     x11, x12
    b.ne    7f
    ldrb    w12, [x10, #S_NLOST]
    cbnz    w12, 7f
    ldr     x12, [x10, #S_SENT]
    ldr     x13, [x10, #S_WRITTEN]
    cmp     x12, x13
    b.lo    7f
5:  and     x11, x11, #(SF_FIN_WANT | SF_FIN_SENT)
    cmp     x11, #SF_FIN_WANT
    b.ne    1b
7:  mov     x9, #1
    str     x9, [x3]
    mov     x0, #QUIC_OK
    ret
8:  str     xzr, [x3]
    mov     x0, #QUIC_OK
    ret
END_FUNCTION quic_app_pending

.macro APP_FIELD field
    ldr     x9, [x19, #\field]
    str     x9, [sp]
    mov     x0, sp
    add     x1, sp, #8
    add     x2, sp, #16
    bl      quic_vput
    ldr     x10, [sp, #16]
    add     x9, sp, #24
97: ldrb    w11, [x9], #1
    strb    w11, [x21], #1
    subs    x10, x10, #1
    b.ne    97b
.endm

/*
 * quic_app_frames(state, request, packet, output, advance) -> QUIC_OK
 * Request words: connection offset, space flags, room, skip.
 * Send pending controls, then visit each stream in connection order.
 */
LOCAL_FUNCTION quic_app_frames
    ENTER   STREAM_PTR_LOCALS, 64
    mov     x27, x0
    mov     x23, x2
    mov     x28, x4
    add     x26, x1, #8
    ldr     x19, [x1]
    add     x19, x27, x19
    ldp     x22, x21, [x1, #16]
    add     x21, x3, x21
    add     x22, x21, x22
    mov     x25, x21
    mov     x9, #8
    str     x9, [sp, #8]
    /* HANDSHAKE_DONE. A one-past-end address of zero still permits the last byte. */
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_DONE_FRAME
    b.eq    1f
    cmp     x21, x22
    b.eq    1f
    MAY_ELICIT 1, 48
    cbz     x0, 1f
    mov     w9, #0x1E
    strb    w9, [x21], #1
    ldr     x9, [x19, #C_FLAGS]
    bic     x9, x9, #CF_DONE_FRAME
    str     x9, [x19, #C_FLAGS]
    ADD_SIMPLE_REF FR_DONE
    add     x0, x23, #PK_FLAGS
    bl      quic_elicit
1:  /* PATH_RESPONSE */
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_CHALLENGE
    b.eq    2f
    sub     x10, x22, x21
    cmp     x10, #9
    b.lo    2f
    MAY_ELICIT 0, 48
    cbz     x0, 2f
    mov     w9, #0x1B
    strb    w9, [x21], #1
    ldr     x9, [x19, #C_CHALLENGE]
    str     x9, [x21], #8
    ldr     x9, [x19, #C_FLAGS]
    bic     x9, x9, #CF_CHALLENGE
    str     x9, [x19, #C_FLAGS]
    add     x0, x23, #PK_FLAGS
    bl      quic_elicit
2:  /* RETIRE_CONNECTION_ID */
    ldr     x24, [x19, #C_RETIRE_SEQ]
    cmn     x24, #1
    b.eq    3f
    sub     x10, x22, x21
    cmp     x10, #9
    b.lo    3f
    MAY_ELICIT 1, 48
    cbz     x0, 3f
    mov     w9, #0x19
    strb    w9, [x21], #1
    APP_FIELD C_RETIRE_SEQ
    mov     x9, #NONE
    str     x9, [x19, #C_RETIRE_SEQ]
    ADD_SIMPLE_REF FR_RETIRE, x24
    add     x0, x23, #PK_FLAGS
    bl      quic_elicit
3:  /* MAX_DATA */
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_MAX_DATA
    b.eq    4f
    sub     x10, x22, x21
    cmp     x10, #9
    b.lo    4f
    MAY_ELICIT 1, 48
    cbz     x0, 4f
    mov     w9, #0x10
    strb    w9, [x21], #1
    APP_FIELD C_RX_MAX
    ldr     x9, [x19, #C_FLAGS]
    bic     x9, x9, #CF_MAX_DATA
    str     x9, [x19, #C_FLAGS]
    ADD_SIMPLE_REF FR_MAX_DATA
    add     x0, x23, #PK_FLAGS
    bl      quic_elicit
4:  /* MAX_STREAMS */
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_MAX_STREAMS
    b.eq    5f
    sub     x10, x22, x21
    cmp     x10, #9
    b.lo    5f
    MAY_ELICIT 1, 48
    cbz     x0, 5f
    mov     w9, #0x12
    strb    w9, [x21], #1
    APP_FIELD C_PEER_MAX
    ldr     x9, [x19, #C_FLAGS]
    bic     x9, x9, #CF_MAX_STREAMS
    str     x9, [x19, #C_FLAGS]
    ADD_SIMPLE_REF FR_MAX_STREAMS
    add     x0, x23, #PK_FLAGS
    bl      quic_elicit
5:  /* The streams, in list order. */
    ldr     x24, [x19, #C_STREAM_HEAD]
6:  cmn     x24, #1
    b.eq    9f
    mov     x0, x24
    STREAM_PTR 0, 64
    ldr     x24, [x0, #S_NEXT]
    ldr     x9, [x0, #S_ID]
    cmn     x9, #1
    b.eq    6b
    sub     x9, x0, x27
    sub     x10, x19, x27
    stp     x9, x10, [sp]
    ldr     x9, [x26, #SP_FLAGS]
    sub     x10, x22, x21
    stp     x9, x10, [sp, #16]
    and     x9, x21, #7
    str     x9, [sp, #32]
    mov     x0, x27
    mov     x1, sp
    mov     x2, x23
    and     x3, x21, #-8
    add     x4, sp, #40
    bl      quic_stream_out
    ldr     x9, [sp, #40]
    add     x21, x21, x9
    b       6b
9:  sub     x9, x21, x25
    str     x9, [x28]
    mov     x0, #QUIC_OK
    LEAVE   STREAM_PTR_LOCALS, 64
END_FUNCTION quic_app_frames
    .space  48, 0  /* Keep following linked helpers at their established addresses. */

/* The gate, varint and control-reference arguments occupy private stack
 * slots. Every varint fits the shared eight-byte staging capacity. */
.macro STREAM_REF kind
    mov     x9, #\kind
    stp     x9, x25, [sp, #32]
    add     x0, sp, #32
    add     x1, x20, #S_GEN
    add     x2, x0, #8
    mov     x3, x23
    bl      quic_stream_ref
.endm

.macro OUT_FIELD field
    ldr     x9, [x20, #\field]
    str     x9, [sp]
    mov     x0, sp
    add     x1, sp, #8
    add     x2, sp, #16
    bl      quic_vput
    ldr     x10, [sp, #16]
    add     x9, sp, #24
97: ldrb    w11, [x9], #1
    strb    w11, [x21], #1
    subs    x10, x10, #1
    b.ne    97b
.endm

/*
 * quic_stream_out(state, request, packet, output, advance) -> QUIC_OK
 * Request words: stream offset, connection offset, space flags, room, skip.
 * Emit control frames, retransmissions and fresh data in order. Publish
 * only the length written at output + skip. x21 cursor, x22 end, x23 packet.
 */
LOCAL_FUNCTION quic_stream_out
    ENTER   0, 96
    mov     x27, x0
    mov     x23, x2
    mov     x28, x4
    add     x26, x1, #16
    ldp     x9, x19, [x1]
    add     x20, x27, x9
    add     x19, x27, x19
    ldp     x22, x21, [x1, #24]
    add     x21, x3, x21
    add     x22, x21, x22
    str     x21, [sp, #80]
    sub     x9, x20, x27
    str     x9, [sp]
    add     x0, x27, #ST_STREAM_OFF
    add     x1, sp, #0
    add     x2, sp, #8
    bl      quic_stream_index
    ldr     x25, [sp, #8]
    mov     x9, #8
    str     x9, [sp, #8]
    /* RESET_STREAM: id, our code, the final size (the bytes written) */
    ldr     x9, [x20, #S_FLAGS]
    tst     x9, #SF_RESET_SEND
    b.eq    1f
    sub     x10, x22, x21
    cmp     x10, #25
    b.lo    1f
    MAY_ELICIT 1, 48
    cbz     x0, 1f
    mov     w9, #0x04
    strb    w9, [x21], #1
    OUT_FIELD S_ID
    OUT_FIELD S_APP_CODE
    OUT_FIELD S_SENT
    ldr     x9, [x20, #S_FLAGS]
    bic     x9, x9, #SF_RESET_SEND
    str     x9, [x20, #S_FLAGS]
    STREAM_REF FR_RESET
    add     x0, x23, #PK_FLAGS
    bl      quic_elicit
1:  ldr     x9, [x20, #S_FLAGS]             /* STOP_SENDING */
    tst     x9, #SF_STOP_SEND
    b.eq    2f
    sub     x10, x22, x21
    cmp     x10, #17
    b.lo    2f
    MAY_ELICIT 1, 48
    cbz     x0, 2f
    mov     w9, #0x05
    strb    w9, [x21], #1
    OUT_FIELD S_ID
    OUT_FIELD S_APP_CODE
    ldr     x9, [x20, #S_FLAGS]
    bic     x9, x9, #SF_STOP_SEND
    str     x9, [x20, #S_FLAGS]
    STREAM_REF FR_STOP
    add     x0, x23, #PK_FLAGS
    bl      quic_elicit
2:  ldr     x9, [x20, #S_FLAGS]             /* MAX_STREAM_DATA */
    tst     x9, #SF_MSD
    b.eq    3f
    tst     x9, #SF_RX_DONE
    b.ne    21f
    sub     x10, x22, x21
    cmp     x10, #17
    b.lo    3f
    MAY_ELICIT 1, 48
    cbz     x0, 3f
    mov     w9, #0x11
    strb    w9, [x21], #1
    OUT_FIELD S_ID
    OUT_FIELD S_RX_MAX
    STREAM_REF FR_MAX_STREAM_DATA
    add     x0, x23, #PK_FLAGS
    bl      quic_elicit
21: ldr     x9, [x20, #S_FLAGS]
    bic     x9, x9, #SF_MSD
    str     x9, [x20, #S_FLAGS]
3:  ldr     x9, [x20, #S_FLAGS]             /* no data after our reset */
    tst     x9, #SF_RESET
    b.ne    9f
4:  ldr     x9, [x20, #S_NLOST]             /* lost ranges */
    tst     x9, #0xFF
    b.eq    5f
    ldp     x10, x11, [x20, #S_LOST]
    sub     x2, x11, x10
    mov     x0, x10
    mov     x1, #0
    mov     x24, #0
    b       70f
71: cbz     x0, 9f
    ldp     x10, x11, [x20, #S_LOST]
    add     x10, x10, x0
    str     x10, [x20, #S_LOST]
    cmp     x10, x11
    b.lo    4b
    add     x0, x20, #S_NLOST
    mov     x1, #S_LOST_CAP
    stp     xzr, x1, [sp]
    mov     x1, sp
    bl      quic_ranges_remove
    b       4b
5:  ldr     x9, [x20, #S_FLAGS]             /* a FIN to send again */
    tst     x9, #SF_FIN_LOST
    b.eq    6f
    ldp     x11, x10, [x20, #S_WRITTEN]
    cmp     x10, x11
    b.lo    6f
    mov     x0, x11
    mov     x1, #1
    mov     x2, #0
    mov     x24, #1
    b       70f
72: ldr     x9, [x20, #S_FLAGS]
    bic     x9, x9, #SF_FIN_LOST
    str     x9, [x20, #S_FLAGS]
6:  ldr     x10, [x20, #S_SENT]             /* new bytes */
    ldr     x11, [x20, #S_WRITTEN]
    sub     x2, x11, x10
    ldr     x12, [x20, #S_TX_MAX]
    subs    x12, x12, x10
    csel    x12, xzr, x12, lo
    cmp     x2, x12
    csel    x2, x2, x12, ls
    ldr     x12, [x19, #C_TX_MAX]
    ldr     x13, [x19, #C_TX_SENT]
    subs    x12, x12, x13
    csel    x12, xzr, x12, lo
    cmp     x2, x12
    csel    x2, x2, x12, ls
    ldr     x9, [x20, #S_FLAGS]
    mov     x1, #0
    tst     x9, #SF_FIN_WANT
    b.eq    61f
    tst     x9, #SF_FIN_SENT
    b.ne    61f
    add     x12, x10, x2
    cmp     x12, x11
    cset    x1, eq                          /* the FIN goes with the last byte */
61: cbnz    x1, 62f
    cbz     x2, 9f
62: mov     x0, x10
    mov     x24, #2
70: stp     x0, x1, [sp]
    stp     x2, x25, [sp, #16]
    sub     x9, x19, x27
    ldr     x10, [x26, #SP_FLAGS]
    stp     x9, x10, [sp, #32]
    sub     x9, x22, x21
    and     x10, x21, #7
    stp     x9, x10, [sp, #48]
    mov     x0, x27
    mov     x1, x20
    mov     x2, sp
    mov     x3, x23
    and     x4, x21, #-8
    add     x5, sp, #64
    bl      quic_stream_frame
    cbnz    x0, 9f
    ldp     x0, x1, [sp, #64]
    cbz     x1, 9f
    add     x21, x21, x1
    cbz     x24, 71b
    cmp     x24, #1
    b.eq    72b
    ldp     x1, x2, [sp, #8]
    ldr     x10, [x20, #S_SENT]
    add     x10, x10, x0
    str     x10, [x20, #S_SENT]
    ldr     x11, [x19, #C_TX_SENT]
    add     x11, x11, x0
    str     x11, [x19, #C_TX_SENT]
    cmp     x0, x2
    b.lo    9f                              /* not all fit: no FIN yet */
    cbz     x1, 9f
    ldr     x9, [x20, #S_FLAGS]
    orr     x9, x9, #SF_FIN_SENT
    str     x9, [x20, #S_FLAGS]
9:  ldr     x9, [sp, #80]
    sub     x9, x21, x9
    str     x9, [x28]
    mov     x0, #0
    LEAVE   0, 96
END_FUNCTION quic_stream_out
    .space  108, 0  /* Keep following linked helpers at their established addresses. */

/* Append the stream control reference to the exclusively borrowed packet. */
LOCAL_FUNCTION quic_stream_ref
    UNWIND_END_PROLOGUE
    ldr     x4, [x3, #PK_NREFS]
    add     x5, x3, #PK_REFS
    add     x5, x5, x4, lsl #4
    ldrb    w6, [x0]
    ldrh    w7, [x1]
    ldr     w8, [x2]
    orr     x6, x6, x7, lsl #16
    orr     x6, x6, x8, lsl #32
    str     x6, [x5]
    str     xzr, [x5, #8]
    add     x4, x4, #1
    str     x4, [x3, #PK_NREFS]
    mov     x0, #QUIC_OK
    ret
END_FUNCTION quic_stream_ref

/* quic_stream_frame(state, stream, request, packet, output, report).
 * Request words are offset, FIN, count, slot, connection offset,
 * space flags, room and initial skip in the aligned output.
 * On status zero the report gives payload bytes and total bytes. */
LOCAL_FUNCTION quic_stream_frame
    ENTER   0, 128
    mov     x27, x0
    mov     x20, x1
    mov     x22, x2
    mov     x23, x3
    mov     x21, x4
    mov     x25, x5
    ldr     x19, [x22, #32]
    add     x19, x27, x19
    add     x26, x22, #40
    MAY_ELICIT 1, 112
    cbz     x0, 8f
    ldr     x9, [x22]
    lsr     x9, x9, #48
    cbnz    x9, 7f
    ldp     x9, x10, [x22, #8]
    orr     x9, x9, x10
    cbz     x9, 8f

    /* The two encoded widths determine how much payload can follow. */
    mov     x9, #8
    str     x9, [sp]
    add     x0, x20, #S_ID
    mov     x1, sp
    add     x2, sp, #8
    bl      quic_vput
    cbnz    x0, 7f
    mov     x0, x22
    mov     x1, sp
    add     x2, sp, #24
    bl      quic_vput
    cbnz    x0, 7f
    ldr     x9, [sp, #8]
    ldr     x10, [sp, #24]
    add     x24, x9, x10
    add     x24, x24, #3
    ldp     x9, x10, [x22, #48]
    subs    x11, x9, x24
    b.lo    6f
    ldp     x12, x26, [x22, #8]
    cmp     x11, x26
    b.hs    1f
    cbz     x11, 6f
    mov     x26, x11
    mov     x12, #0
1:  str     x12, [sp, #56]
    str     x26, [sp, #40]
    add     x9, x9, x10
    add     x11, x24, x10
    add     x24, x24, x26
    stp     x9, x11, [sp, #104]
    add     x0, sp, #40
    add     x1, sp, #48
    bl      quic_vput2
    ldr     x9, [x22]
    stp     x9, x26, [sp, #80]
    ldr     x9, [x27, #ST_SIZE]
    str     x9, [sp, #96]
    mov     x0, x20
    mov     x1, x27
    add     x2, sp, #80
    add     x3, sp, #96
    mov     x4, x21
    bl      quic_stream_read
    cbnz    x0, 7f

    /* Publish the header and reference only after queue validation. */
    ldr     x10, [x22, #56]
    add     x21, x21, x10
    ldr     x10, [sp, #56]
    mov     x9, #0x0e
    orr     x9, x9, x10
    strb    w9, [x21], #1
    add     x11, sp, #16
    ldr     x12, [sp, #8]
2:  ldrb    w9, [x11], #1
    strb    w9, [x21], #1
    subs    x12, x12, #1
    b.ne    2b
    add     x11, sp, #32
    ldr     x12, [sp, #24]
3:  ldrb    w9, [x11], #1
    strb    w9, [x21], #1
    subs    x12, x12, #1
    b.ne    3b
    ldrb    w9, [sp, #48]
    strb    w9, [x21]
    ldrb    w9, [sp, #49]
    strb    w9, [x21, #1]
    mov     w9, #FR_STREAM
    strb    w9, [sp, #64]
    strb    w10, [sp, #65]
    ldr     w9, [x20, #S_GEN]
    strh    w9, [sp, #66]
    ldr     w9, [x22, #24]
    str     w9, [sp, #68]
    ldr     x9, [x22]
    orr     x9, x9, x26, lsl #48
    str     x9, [sp, #72]
    mov     x0, x23
    add     x1, sp, #64
    bl      quic_add_ref
    add     x0, x23, #PK_FLAGS
    bl      quic_elicit
    stp     x26, x24, [x25]
    b       9f
8:  stp     xzr, xzr, [x25]
    mov     x0, #0
    b       9f
6:  mov     x0, #1
    b       9f
7:  mov     x0, #2
9:  LEAVE   0, 128
END_FUNCTION quic_stream_frame

/*
 * Validate the linked send queue against the caller's arena extent. A positive
 * chunk length consumes the logical byte budget, even if it is not copied.
 * See the pointer-buffer contract in docs/reference/packets.md.
 */
LOCAL_FUNCTION quic_stream_read
    UNWIND_END_PROLOGUE
    ldr     x5, [x3, #Q_READ_DST_START]
    ldr     x9, [x3, #Q_READ_DST_EXTENT]
    subs    x9, x9, x5
    b.lo    8f
    ldr     x6, [x2, #Q_READ_COUNT]
    cmp     x9, x6
    b.lo    8f
    cbz     x6, 9f
    add     x4, x4, x5
    ldr     x5, [x2, #Q_READ_OFFSET]
    ldr     x3, [x3, #Q_READ_ARENA_EXTENT]
    ldr     x9, [x0, #S_WRITTEN]
    lsr     x10, x9, #62
    cbnz    x10, 7f
    subs    x9, x9, x5
    b.lo    7f
    cmp     x9, x6
    b.lo    7f
    ldr     x10, [x0, #S_Q_BASE]
    subs    x5, x5, x10
    b.lo    7f
    add     x9, x9, x5                     /* retained byte count */
    cmp     x3, x9
    b.lo    7f
    subs    x3, x3, #Q_DATA
    b.lo    7f
    ldr     x7, [x0, #S_Q_HEAD]
    mov     x0, x9
1:  cbz     x7, 6f
    tst     x7, #7
    b.ne    7f
    subs    x9, x3, x7                     /* room after the chunk header */
    b.lo    7f
    add     x10, x1, x7
    ldr     x2, [x10, #Q_LEN]
    cbz     x2, 7f
    cmp     x9, x2
    b.lo    7f
    subs    x0, x0, x2
    b.lo    7f
    ldr     x7, [x10, #Q_NEXT]
    cmp     x5, x2
    b.hs    5f
    cbz     x6, 1b
    add     x10, x10, #Q_DATA
    add     x10, x10, x5
    sub     x2, x2, x5
2:  ldrb    w9, [x10]
    strb    w9, [x4]
    add     x10, x10, #1
    add     x4, x4, #1
    subs    x6, x6, #1
    b.eq    3f
    subs    x2, x2, #1
    b.ne    2b
3:  mov     x5, xzr
    b       1b
5:  sub     x5, x5, x2
    b       1b
6:  cbz     x0, 9f
7:  mov     x0, #QUIC_INVALID_ARGUMENT
    ret
8:  mov     x0, #QUIC_BUFFER_TOO_SMALL
    ret
9:  mov     x0, #QUIC_OK
    ret
END_FUNCTION quic_stream_read

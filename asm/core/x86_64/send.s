/*
 * Sending (RFC 9000 sections 12, 13, 14 and 17): datagrams of up to three
 * coalesced packets, their frames by priority, the padding of datagrams with
 * Initial packets, packet protection, the records for recovery, the
 * anti-amplification limit and the congestion window.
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
    mov     %rdi, %r15
    mov     %rdx, %r14
    mov     (%rsi), %rbx
    add     %r15, %rbx
1:  cmpq    $CS_DRAINING, C_STATE(%rbx)
    jae     9f
    cmpq    $0, C_ROLE(%rbx)
    je      2f
    testq   $CF_VALIDATED, C_FLAGS(%rbx)
    jnz     2f
    /* Match recovery's unsigned 128-bit comparison: 3*rx >= tx + MAX_DATAGRAM. */
    mov     C_RX_BYTES(%rbx), %rax
    mov     $3, %ecx
    mul     %rcx
    mov     C_TX_BYTES(%rbx), %rcx
    xor     %r10d, %r10d
    add     $MAX_DATAGRAM, %rcx
    adc     $0, %r10
    cmp     %rcx, %rax
    sbb     %r10, %rdx
    jb      8f
2:  mov     SC_ACTIONS(%r14), %rdi
    lea     SC_RESERVE(%r14), %rsi
    lea     SC_ROOM(%r14), %rdx
    call    quic_room
    mov     SC_ROOM(%r14), %rax
    cmp     $(QUIC_ACT_DATA + MAX_DATAGRAM + 8), %rax
    jb      9f
    /* Save ordinary congestion admission before the packet builder updates flight. */
    mov     C_CWND(%rbx), %rax
    sub     C_IN_FLIGHT(%rbx), %rax
    setae   %cl
    cmp     $MAX_DATAGRAM, %rax
    setae   %al
    and     %al, %cl
    mov     %cl, X23(%rsp)
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, (32 + QDG_CONN)(%rsp)
    movq    $MAX_DATAGRAM, (32 + QDG_MAX)(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    mov     %r14, %rdx
    lea     (32 + QDG_REQUEST_SIZE)(%rsp), %rcx
    call    quic_datagram
    test    %rax, %rax
    jnz     9f
    mov     (32 + QDG_REQUEST_SIZE + QDG_LEN)(%rsp), %r12
    test    %r12, %r12
    jz      7f
    lea     (QUIC_ACT_DATA + 7)(%r12), %rsi
    and     $-8, %rsi
    mov     $QUIC_ACTION_SEND, %edi
    APPEND_ACTION (32 + COPY_LOCALS + QDG_CALL_FRAME), 9f
    mov     %rax, %r13
    mov     C_SOCKET(%rbx), %rcx
    mov     %rcx, QUIC_ACT_SOCKET(%r13)
    lea     QUIC_ACT_ADDR(%r13), %rdi
    lea     C_ADDR(%rbx), %rsi
    mov     $QUIC_ADDR_SIZE, %edx
    COPY_BYTES 0, QDG_CALL_FRAME
    mov     %r12, QUIC_ACT_COUNT(%r13)
    lea     QUIC_ACT_DATA(%r13), %rdi
    lea     (32 + QDG_REQUEST_SIZE + QDG_DATA)(%rsp), %rsi
    mov     %r12, %rdx
    COPY_BYTES 0, QDG_CALL_FRAME
    add     %r12, C_TX_BYTES(%rbx)
    cmpb    $0, X23(%rsp)
    je      1b
    mov     C_IN_FLIGHT(%rbx), %rax
    cmp     C_CWND(%rbx), %rax
    jb      1b
    andq    $~CF_CWND_UNDERUSED, C_FLAGS(%rbx)
    jmp     1b
7:  /* Classify an empty build after external send capacity is established. */
    cmpq    $CS_ACTIVE, C_STATE(%rbx)
    jne     9f
    mov     (C_SPACES + SPACE_APP * SP_SIZE + SP_FLAGS)(%rbx), %rax
    and     $(SPF_TX | SPF_DISCARDED), %eax
    cmp     $SPF_TX, %eax
    jne     9f
    mov     C_SENT_COUNT(%rbx), %rax
    cmp     C_SENT_CAP(%rbx), %rax
    jae     9f
    mov     C_IN_FLIGHT(%rbx), %rax
    cmp     C_CWND(%rbx), %rax
    jae     6f
    /* Reuse the request and empty outcome words for the strict query. */
    movq    $1, (32 + QDG_MAX)(%rsp)
    mov     %r15, %rdi
    lea     (32 + QDG_CONN)(%rsp), %rsi
    lea     (32 + QDG_MAX)(%rsp), %rdx
    lea     (32 + QDG_REQUEST_SIZE + QDG_LEN)(%rsp), %rcx
    call    quic_app_pending
    cmpq    $0, (32 + QDG_REQUEST_SIZE + QDG_LEN)(%rsp)
    jne     5f
    lea     C_SPACES(%rbx), %rax
    mov     $3, %edx
3:  mov     SP_FLAGS(%rax), %ecx
    and     $(SPF_TX | SPF_DISCARDED), %ecx
    cmp     $SPF_TX, %ecx
    jne     4f
    testq   $SPF_PROBE, SP_FLAGS(%rax)
    jnz     5f
    mov     SP_CTX_SENT(%rax), %rcx
    cmp     SP_CTX_LEN(%rax), %rcx
    jb      5f
4:  add     $SP_SIZE, %rax
    dec     %edx
    jnz     3b
    orq     $CF_CWND_UNDERUSED, C_FLAGS(%rbx)
    jmp     9f
5:  /* Full ordinary admission leaves a build shortage independent of cwnd. */
    cmpb    $0, X23(%rsp)
    jne     9f
6:  andq    $~CF_CWND_UNDERUSED, C_FLAGS(%rbx)
    jmp     9f
8:  /* This also runs after a SEND consumed the last usable credit. */
    mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    call    quic_set_loss_timer
9:  xor     %eax, %eax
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
    cmpq    $MAX_DATAGRAM, QDG_MAX(%rsi)
    jb      10f
    mov     %rdi, %r15
    mov     QDG_CONN(%rsi), %rbx
    mov     %rbx, (32 + DGM_HISTORY_REQUEST + QHR_CONN)(%rsp)
    add     %r15, %rbx
    mov     %rdx, %r14
    mov     %rcx, (32 + DGM_OUTCOME)(%rsp)
    lea     QDG_DATA(%rcx), %rbp
    mov     $MAX_DATAGRAM, %r12d
    mov     %rbp, %r13
    movq    $0, X26(%rsp)
    movq    $0, X24(%rsp)
    movq    $0, X25(%rsp)
    movq    $0, X23(%rsp)
1:  cmpq    $3, X23(%rsp)
    jae     3f
    mov     X23(%rsp), %rsi
    SPACE_PTR 0, DGM_FRAME
    mov     SP_FLAGS(%rax), %rcx
    test    $SPF_TX, %cl
    jz      2f
    test    $SPF_DISCARDED, %cl
    jnz     2f
    mov     %r13, %rdx
    sub     %rbp, %rdx
    neg     %rdx
    add     %r12, %rdx                      /* room left */
    cmp     $96, %rdx
    jb      3f
    /* A packet builder sees only the committed occupancy of the flight ring. */
    cmpq    $0, X26(%rsp)
    je      12f
    mov     C_SENT_CAP(%rbx), %rax
    sub     C_SENT_COUNT(%rbx), %rax
    cmp     %rax, X26(%rsp)
    jae     3f
12: mov     X24(%rsp), %rax
    inc     %rax
    mov     %rax, (32 + DGM_HISTORY_REQUEST + QHR_SLOTS)(%rsp)
    mov     %r15, %rdi
    lea     (32 + DGM_HISTORY_REQUEST)(%rsp), %rsi
    call    quic_history_reserve
    test    %rax, %rax
    jz      13f
    cmpq    $0, X24(%rsp)
    je      9f
    jmp     3f
13: mov     %r13, %rdx
    sub     %rbp, %rdx
    lea     (32 + DGM_BUILD)(%rsp), %rsi
    mov     X23(%rsp), %rdi
    mov     %rdi, QPB_SPACE(%rsi)
    mov     %rdx, QPB_START(%rsi)
    imul    $PK_SIZE, X24(%rsp), %rcx
    lea     (32 + DGM_PACKETS)(%rsp,%rcx), %rcx
    mov     %r15, %rdi
    mov     %rbp, %rdx
    call    quic_packet_build
    imul    $PK_SIZE, X24(%rsp), %rcx
    lea     (32 + DGM_PACKETS)(%rsp,%rcx), %rcx
    mov     PK_PAYLOAD(%rcx), %rax
    test    %rax, %rax
    je      2f
    add     PK_HEADER(%rcx), %rax
    add     $TAG_LEN, %rax
    add     %rax, %r13
    incq    X24(%rsp)
    mov     PK_FLAGS(%rcx), %eax
    shr     $1, %eax                      /* SRF_ELICIT is bit 1 */
    and     $1, %eax
    add     %rax, X26(%rsp)
    cmpq    $SPACE_INITIAL, X23(%rsp)
    jne     2f
    cmpq    $0, C_ROLE(%rbx)
    je      11f
    testb   $SRF_ELICIT, PK_FLAGS(%rcx)
    jz      2f
11: movq    $1, X25(%rsp)
2:  incq    X23(%rsp)
    jmp     1b
3:  cmpq    $0, X24(%rsp)
    je      8f
    cmpq    $0, X25(%rsp)                   /* padding: into the last packet */
    je      5f
    mov     %r13, %rax
    sub     %rbp, %rax
    cmp     $MAX_DATAGRAM, %rax
    jae     5f
    mov     $MAX_DATAGRAM, %ecx
    sub     %rax, %rcx                      /* bytes to add */
    mov     X24(%rsp), %rax
    dec     %rax
    imul    $PK_SIZE, %rax, %rax
    lea     (32 + DGM_PACKETS)(%rsp,%rax), %rax
    mov     %rcx, SC_FRAME(%r14)
    mov     %rax, (SC_FRAME + 8)(%r14)
    lea     -TAG_LEN(%r13), %rdi            /* pad before the last tag */
    mov     %rcx, %rsi
    ZERO_BYTES 0, DGM_FRAME, 1                       /* PADDING frames */
    mov     SC_FRAME(%r14), %rcx
    mov     (SC_FRAME + 8)(%r14), %rax
    add     %rcx, PK_PAYLOAD(%rax)
    add     %rcx, %r13
    orq     $SRF_FLIGHT, PK_FLAGS(%rax)
5:  movq    $0, X23(%rsp)                   /* protect and record each packet */
6:  mov     X23(%rsp), %rax
    cmp     X24(%rsp), %rax
    jae     8f
    imul    $PK_SIZE, %rax, %rax
    lea     (32 + DGM_PACKETS)(%rsp,%rax), %rdi
    mov     %rdi, X26(%rsp)
    mov     %rbp, %rsi
    call    quic_packet_finish
    mov     C_SENT_CAP(%rbx), %rax
    shl     $7, %rax
    add     C_SENT(%rbx), %rax
    add     %r15, %rax                     /* history descriptor */
    mov     QPH_OFFSET(%rax), %rdx
    imul    $QPH_ENTRY_SIZE, QPH_COUNT(%rax), %rcx
    add     %r15, %rdx
    add     %rcx, %rdx
    mov     X26(%rsp), %rdi
    mov     PK_PN(%rdi), %rcx
    mov     %rcx, QPH_PN(%rdx)
    mov     ST_NOW(%r15), %rcx
    mov     %rcx, QPH_TIME(%rdx)
    mov     PK_SPACE(%rdi), %rcx
    testq   $SRF_ELICIT, PK_FLAGS(%rdi)
    jnz     7f
    or      $QPH_NONELICITING, %rcx
7:  mov     %rcx, QPH_INFO(%rdx)           /* space and provenance, ACKED clear */
    incq    QPH_COUNT(%rax)
    incq    X23(%rsp)
    jmp     6b
8:  mov     %r13, %rax
    sub     %rbp, %rax
    mov     (32 + DGM_OUTCOME)(%rsp), %rcx
    mov     %rax, QDG_LEN(%rcx)
    xor     %eax, %eax
    jmp     9f
10: mov     $QUIC_BUFFER_TOO_SMALL, %eax
9:  LEAVE   SPACE_PTR_LOCALS, DGM_FRAME
END_FUNCTION quic_datagram

/*
 * quic_packet_finish(packet, datagram): the Length of a long header, then protection,
 * then the record of an ack-eliciting or padded packet. A client drops its
 * Initial keys when it sends its first Handshake packet (RFC 9001 section 4.9.1).
 * rbp the packet, r12 the space record, r13 the packet size.
 */
LOCAL_FUNCTION quic_packet_finish
    ENTER   SPACE_PTR_LOCALS, 32, 2
    mov     %rdi, %rbp
    mov     %rsi, %r13
    cmpq    $0, PK_LEN_AT(%rbp)
    jz      1f
    mov     PK_PAYLOAD(%rbp), %rsi
    add     $(PN_LEN + TAG_LEN), %rsi
    mov     %rsi, 32(%rsp)
    lea     32(%rsp), %rdi
    lea     40(%rsp), %rsi
    call    quic_vput2
    mov     PK_LEN_AT(%rbp), %eax
    add     %r13, %rax
    mov     40(%rsp), %cl
    mov     %cl, 0(%rax)
    mov     41(%rsp), %cl
    mov     %cl, 1(%rax)
1:  mov     PK_SPACE(%rbp), %rsi
    SPACE_PTR 0, 32
    mov     %rax, %r12
    lea     SP_TX_KEYS(%r12), %rdi
    mov     PK_START(%rbp), %rsi
    add     %r13, %rsi
    mov     PK_HEADER(%rbp), %rdx
    mov     PK_PAYLOAD(%rbp), %rcx
    mov     PK_PN(%rbp), %r8
    lea     SC_PKT_WORK(%r14), %r9
    call    quic_seal
    mov     %rax, %r13                      /* the packet size */
    testq   $SRF_ELICIT, PK_FLAGS(%rbp)
    jz      2f
    /* Reuse PK_PAYLOAD and PK_LEN_AT after sealing. */
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rbp, %rsi
    add     $PK_PAYLOAD, %rsi
    mov     %rax, QRS_CONN(%rsi)
    mov     %r13, QRS_BYTES(%rsi)
    mov     %r15, %rdi
    call    quic_record_sent
    testq   $CF_ELICIT_SENT, C_FLAGS(%rbx)
    jnz     2f
    orq     $CF_ELICIT_SENT, C_FLAGS(%rbx)  /* the first ack-eliciting packet since the last one received */
    mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    lea     (ST_CONFIG + QUIC_CFG_KEEP_ALIVE)(%r15), %rdx
    call    quic_idle_reset
2:  cmpq    $SPACE_APP, PK_SPACE(%rbp)
    jne     3f
    incq    C_PHASE_SENT(%rbx)
3:  cmpq    $SPACE_HANDSHAKE, PK_SPACE(%rbp)
    jne     9f
    cmpq    $0, C_ROLE(%rbx)
    jne     9f
    INITIAL_REQUEST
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
    mov     %rdi, %r15
    mov     QPB_CONN(%rsi), %rbx
    add     %r15, %rbx
    mov     QPB_SPACE(%rsi), %rbp
    mov     QPB_START(%rsi), %r12
    mov     %rdx, %r13
    mov     %rcx, %r14
    SPACE_PTR 0, 48, %rbp
    mov     %rax, X26(%rsp)
    mov     %r14, %rdi
    mov     $PK_SIZE, %esi
    ZERO_BYTES SPACE_PTR_LOCALS, 48
    mov     %r12, PK_START(%r14)
    add     %r13, %r12
    mov     %rbp, PK_SPACE(%r14)
    mov     X26(%rsp), %rcx
    mov     SP_NEXT_PN(%rcx), %rcx
    mov     %rcx, PK_PN(%r14)
    /* The header. */
    mov     %r12, %rdi
    cmp     $SPACE_APP, %rbp
    je      2f
    mov     $0xC3, %eax                     /* long: Initial (type 0) or Handshake (type 2), 4-byte number */
    cmp     $SPACE_HANDSHAKE, %rbp
    jne     11f
    mov     $0xE3, %eax
11: movb    %al, (%rdi)
    movl    $0x01000000, 1(%rdi)            /* version 1 */
    mov     (C_RCID + QUIC_CID_LENGTH)(%rbx), %rdx
    movb    %dl, 5(%rdi)
    add     $6, %rdi
    lea     (C_RCID + QUIC_CID_ID)(%rbx), %rsi
    MOVE_BYTES_FORWARD
    movb    $8, (%rax)
    mov     C_LCID(%rbx), %rcx
    mov     %rcx, 1(%rax)
    add     $9, %rax
    mov     %rax, X24(%rsp)
    cmp     $SPACE_INITIAL, %rbp
    jne     1f
    xor     %esi, %esi                      /* the token: a client's Retry token, else empty */
    cmpq    $0, C_ROLE(%rbx)
    jne     12f
    mov     C_TOKEN_LEN(%rbx), %rsi
12: lea     (MAX_DATAGRAM - TAG_LEN - 8)(%r13), %rcx
    sub     %rax, %rcx                      /* reserve token width, Length and packet number */
    cmp     %rcx, %rsi
    ja      8f
    mov     %rsi, X25(%rsp)
    mov     %rax, %rdi
    QUIC_VPUT_WIRE 32
    mov     %rax, X24(%rsp)
    cmpq    $0, X25(%rsp)
    je      1f
    mov     %rax, %rdi
    mov     C_TOKEN(%rbx), %rsi
    add     %r15, %rsi
    mov     X25(%rsp), %rdx
    MOVE_BYTES_FORWARD
    mov     %rax, X24(%rsp)
1:  mov     X24(%rsp), %rax                 /* Length: written when the payload is known */
    mov     %rax, %rcx
    sub     %r13, %rcx
    mov     %rcx, PK_LEN_AT(%r14)
    add     $2, %rax
    mov     %rax, X24(%rsp)
    jmp     3f
2:  mov     C_KEY_PHASE(%rbx), %rax         /* short: the key phase, 4-byte number */
    shl     $2, %eax
    or      $0x43, %eax
    movb    %al, (%rdi)
    inc     %rdi
    mov     (C_RCID + QUIC_CID_LENGTH)(%rbx), %rdx
    lea     (C_RCID + QUIC_CID_ID)(%rbx), %rsi
    MOVE_BYTES_FORWARD
    mov     %rax, X24(%rsp)
3:  mov     PK_PN(%r14), %rax
    bswap   %eax
    mov     X24(%rsp), %rdx
    movl    %eax, (%rdx)
    add     $4, %rdx
    mov     %rdx, %rax
    sub     %r12, %rax
    mov     %rax, PK_HEADER(%r14)
    mov     %r13, %rcx
    sub     %rcx, %rdx
    mov     %rdx, (32 + QFO_START)(%rsp)
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, (32 + QFO_CONN)(%rsp)
    mov     X26(%rsp), %rax
    sub     %r15, %rax
    mov     %rax, (32 + QFO_SPACE)(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    mov     %r14, %rdx
    lea     56(%rsp), %r8
    call    quic_frames_out
    mov     56(%rsp), %rax
    test    %rax, %rax
    jz      8f
    mov     %rax, PK_PAYLOAD(%r14)
    mov     X26(%rsp), %rcx
    incq    SP_NEXT_PN(%rcx)
8:  xor     %eax, %eax
    LEAVE   SPACE_PTR_LOCALS + COPY_LOCALS, 48
END_FUNCTION quic_packet_build
    .space  112, 0  /* Keep following linked helpers at their established addresses. */

/*
 * quic_may_elicit(connection, packet_fields, space_flags, needs_ref, allowed)
 * stores the admission Boolean and returns QUIC_OK.
 * The connection remains the first argument for quic_ring_free.
 */
LOCAL_FUNCTION quic_may_elicit
    sub     $56, %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     %rcx, 24(%rsp)
    mov     %r8, 32(%rsp)
    lea     40(%rsp), %rsi
    call    quic_ring_free
    mov     0(%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rdx
    mov     24(%rsp), %rcx
    mov     32(%rsp), %r8
    cmpq    $SR_MAX_FRAMES, (PK_NREFS - PK_FLAGS)(%rsi)
    setb    %al
    cmpq    $0, (%rcx)
    sete    %r9b
    or      %r9b, %al
    testq   $SRF_ELICIT, (%rsi)
    setne   %r9b
    testq   $SPF_PROBE, (%rdx)
    setne   %r10b
    or      %r10b, %r9b
    mov     C_IN_FLIGHT(%rdi), %r10
    add     $MAX_DATAGRAM, %r10
    setae   %r11b
    cmp     C_CWND(%rdi), %r10
    setbe   %r10b
    and     %r11b, %r10b
    or      %r10b, %r9b
    and     %r9b, %al
    movzbl  %al, %eax
    and     40(%rsp), %rax
    mov     %rax, (%r8)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $56, %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_may_elicit

/* Adapt the packet builder's context and read the Boolean for the frame gate. */
.macro MAY_ELICIT needs_ref, slot
    movq    $\needs_ref, (32 + \slot)(%rsp)
    mov     %rbx, %rdi
    mov     (%rsp), %rsi
    add     $PK_FLAGS, %rsi
    lea     SP_FLAGS(%r14), %rdx
    lea     (32 + \slot)(%rsp), %rcx
    lea     (40 + \slot)(%rsp), %r8
    call    quic_may_elicit
    mov     (40 + \slot)(%rsp), %rax
.endm

/* quic_elicit(flags): mark the packet ack-eliciting and in flight. */
LOCAL_FUNCTION quic_elicit
    UNWIND_END_PROLOGUE
    orq     $(SRF_ELICIT | SRF_FLIGHT), (%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION quic_elicit

/* Append a prepared frame reference to the exclusively borrowed packet. */
LOCAL_FUNCTION quic_add_ref
    UNWIND_END_PROLOGUE
    mov     PK_NREFS(%rdi), %rcx
    mov     %rcx, %rdx
    shl     $4, %rdx
    lea     PK_REFS(%rdi,%rdx), %rdx
    mov     0(%rsi), %r8
    mov     8(%rsi), %r9
    mov     %r8, 0(%rdx)
    mov     %r9, 8(%rdx)
    add     $1, %rcx
    mov     %rcx, PK_NREFS(%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION quic_add_ref

.macro REF_ARGS
    mov     (%rsp), %rdi
    lea     112(%rsp), %rsi
.endm

.macro ADD_SIMPLE_REF kind, value=
    movq    $\kind, 32(%rsp)
    .ifnb \value
    mov     \value, 40(%rsp)
    .else
    movq    $0, 40(%rsp)
    .endif
    mov     %r14, %rdi
    lea     32(%rsp), %rsi
    call    quic_add_ref
.endm

/*
 * quic_frames_out(state, request, packet, datagram, advance) -> status.
 * Request words give the connection and space offsets from state and
 * the first free byte in the datagram. The packet supplies the space ID.
 * ACK; CONNECTION_CLOSE alone when closing; CRYPTO; then in the Application
 * space HANDSHAKE_DONE, PATH_RESPONSE, RETIRE_CONNECTION_ID, MAX_DATA,
 * MAX_STREAMS and the stream frames; PING for a probe or a keep-alive.
 * rbp space, r12 position, r13 end.
 */
LOCAL_FUNCTION quic_frames_out
    ENTER   SPACE_PTR_LOCALS + COPY_LOCALS, 96
    mov     %rdi, %r15
    mov     QFO_CONN(%rsi), %rbx
    add     %r15, %rbx
    mov     QFO_SPACE(%rsi), %r14
    add     %r15, %r14
    mov     %rdx, (%rsp)
    mov     PK_SPACE(%rdx), %rbp
    mov     QFO_START(%rsi), %r12
    add     %rcx, %r12
    lea     (MAX_DATAGRAM - TAG_LEN)(%rcx), %r13
    mov     %r12, 8(%rsp)
    mov     %r8, 16(%rsp)
    cmpq    $CS_CLOSING, C_STATE(%rbx)      /* closing: CONNECTION_CLOSE alone */
    je      2f
    /* ACK */
    cmpq    $0, SP_NRANGES(%r14)
    je      3f
    mov     SP_ACK_COUNT(%r14), %rcx
    testq   $SPF_ACK_NOW, SP_FLAGS(%r14)
    jnz     1f
    test    %rcx, %rcx
    jz      3f
    cmp     $SPACE_APP, %rbp
    jne     1f
    mov     ST_NOW(%r15), %rdx
    cmp     SP_ACK_AT(%r14), %rdx
    jae     1f
    mov     %rbx, %rsi
    sub     %r15, %rsi
    mov     %rsi, 32(%rsp)
    movq    $0, 40(%rsp)                     /* delayed ACK heuristic */
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    lea     48(%rsp), %rcx
    call    quic_app_pending
    cmpq    $0, 48(%rsp)
    je      3f
1:  lea     (TAG_LEN - MAX_DATAGRAM)(%r13), %rdx
    mov     %r12, %rax
    sub     %rdx, %rax
    mov     %rax, 32(%rsp)
    mov     ST_NOW(%r15), %rax
    mov     %rax, 40(%rsp)
    mov     %rbp, 48(%rsp)
    mov     %r14, %rdi
    lea     32(%rsp), %rsi
    lea     56(%rsp), %rcx
    call    quic_ack_frame
    mov     56(%rsp), %rax
    test    %rax, %rax
    jz      3f
    lea     (TAG_LEN - MAX_DATAGRAM)(%r13,%rax), %r12
    movq    $0, SP_ACK_COUNT(%r14)
    movq    $NONE, SP_ACK_AT(%r14)
    andq    $~SPF_ACK_NOW, SP_FLAGS(%r14)
    jmp     3f
2:  testq   $CF_CLOSE_FRAME, C_FLAGS(%rbx)
    jz      90f
    mov     %r13, %rax
    sub     %r12, %rax
    cmp     $24, %rax
    jb      90f
    testq   $CF_APP_CLOSE, C_FLAGS(%rbx)
    jz      21f
    cmp     $SPACE_APP, %rbp
    jne     22f
    movb    $0x1D, (%r12)                   /* the application's close */
    jmp     25f
22: movl    $0x0C1C, (%r12)                 /* transport close with APPLICATION_ERROR */
    add     $4, %r12
    jmp     23f
21: movb    $0x1C, (%r12)
25: lea     1(%r12), %rdi
    mov     C_ERROR(%rbx), %rsi
    QUIC_VPUT_WIRE 64
    movb    $0, (%rax)
    lea     1(%rax), %r12
    testq   $CF_APP_CLOSE, C_FLAGS(%rbx)
    jnz     23f
    movb    $0, (%r12)
    inc     %r12
23: cmp     $SPACE_APP, %rbp                /* every space with keys gets one; the flag goes with the last */
    je      24f
    mov     $SPACE_APP, %esi
    SPACE_PTR 0, 96
    testq   $SPF_TX, SP_FLAGS(%rax)
    jnz     90f
    cmp     $SPACE_HANDSHAKE, %rbp
    je      24f
    mov     $SPACE_HANDSHAKE, %esi
    SPACE_PTR 0, 96
    mov     SP_FLAGS(%rax), %rcx
    test    $SPF_TX, %cl
    jz      24f
    test    $SPF_DISCARDED, %cl
    jz      90f
24: andq    $~CF_CLOSE_FRAME, C_FLAGS(%rbx)
    jmp     90f
3:  /* CRYPTO */
    mov     SP_CTX_SENT(%r14), %rcx
    cmp     SP_CTX_LEN(%r14), %rcx
    jae     4f
    MAY_ELICIT 1, 80
    test    %rax, %rax
    jz      4f
    mov     %r13, %rdx
    sub     %r12, %rdx
    cmp     $(1 + 8 + 2), %rdx              /* type, offset, 2-byte length */
    jbe     4f
    sub     $(1 + 8 + 2), %rdx
    mov     SP_CTX_SENT(%r14), %rcx
    mov     SP_CTX_LEN(%r14), %r8
    sub     %rcx, %r8
    cmp     %rdx, %r8
    jbe     31f                             /* the bytes that fit */
    mov     %rdx, %r8
31: movb    $0x06, (%r12)
    inc     %r12
    mov     %rcx, 112(%rsp)
    mov     %r8, 120(%rsp)
    mov     %r12, %rdi
    mov     %rcx, %rsi
    QUIC_VPUT_WIRE 64
    mov     %rax, %r12
    mov     120(%rsp), %rsi
    mov     %rsi, 32(%rsp)
    lea     32(%rsp), %rdi
    lea     40(%rsp), %rsi
    call    quic_vput2
    mov     40(%rsp), %cl
    mov     %cl, 0(%r12)
    mov     41(%rsp), %cl
    mov     %cl, 1(%r12)
    lea     2(%r12), %rdi
    mov     SP_CTX(%r14), %rsi
    add     %r15, %rsi
    add     112(%rsp), %rsi
    mov     120(%rsp), %rdx
    COPY_BYTES SPACE_PTR_LOCALS, 96
    mov     %rax, %r12
    mov     112(%rsp), %rcx
    mov     120(%rsp), %rdx
    lea     (%rcx,%rdx), %r8
    mov     %r8, SP_CTX_SENT(%r14)
    shl     $48, %rdx
    or      %rcx, %rdx
    movq    $FR_CRYPTO, 112(%rsp)
    mov     %rdx, 120(%rsp)
    REF_ARGS
    call    quic_add_ref
    mov     (%rsp), %rdi
    add     $PK_FLAGS, %rdi
    call    quic_elicit
4:  cmp     $SPACE_APP, %rbp
    jne     80f
    cmpq    $CS_ACTIVE, C_STATE(%rbx)
    jne     80f
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    mov     SP_FLAGS(%r14), %rax
    mov     %rax, 40(%rsp)
    mov     %r13, %rax
    sub     %r12, %rax
    mov     %rax, 48(%rsp)
    mov     %r12, %rax
    and     $7, %eax
    mov     %rax, 56(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    mov     (%rsp), %rdx
    mov     %r12, %rcx
    and     $-8, %rcx
    lea     64(%rsp), %r8
    call    quic_app_frames
    add     64(%rsp), %r12
80: /* PING: a probe, or a keep-alive, with no other ack-eliciting frame */
    mov     (%rsp), %rax
    testq   $SRF_ELICIT, PK_FLAGS(%rax)
    jnz     85f
    testq   $SPF_PROBE, SP_FLAGS(%r14)
    jnz     81f
    cmp     $SPACE_APP, %rbp
    jne     90f
    testq   $CF_PING, C_FLAGS(%rbx)
    jz      90f
81: cmp     %r13, %r12
    jae     90f
    MAY_ELICIT 0, 80
    test    %rax, %rax
    jz      90f
    movb    $0x01, (%r12)
    inc     %r12
    mov     (%rsp), %rdi
    add     $PK_FLAGS, %rdi
    call    quic_elicit
    andq    $~CF_PING, C_FLAGS(%rbx)
85: andq    $~SPF_PROBE, SP_FLAGS(%r14)
90: sub     8(%rsp), %r12
    mov     16(%rsp), %rcx
    mov     %r12, (%rcx)
    xor     %eax, %eax
    LEAVE   SPACE_PTR_LOCALS + COPY_LOCALS, 96
END_FUNCTION quic_frames_out

/*
 * quic_ack_frame(space, request, packet, next) -> status.
 * The aligned packet prefix ends at the datagram limit minus TAG_LEN.
 * Request words are the packet offset, current time and packet space ID.
 * The offset after an emitted ACK is positive. Zero means deferral.
 */
LOCAL_FUNCTION quic_ack_frame
    ENTER   0, 16, 2
    mov     %rdx, %r12
    mov     %rsi, %rbp
    lea     SP_RANGES(%rdi), %rbx
    mov     %rcx, %r13
    mov     (%rsi), %rcx
    mov     $(MAX_DATAGRAM - TAG_LEN), %eax
    sub     %rcx, %rax
    cmp     $40, %rax
    jb      8f
    mov     SP_NRANGES(%rdi), %r8
    dec     %r8
    sub     $32, %rax
    shr     $4, %rax
    cmp     %r8, %rax
    jae     11f
    mov     %rax, %r8
11: mov     %r8, 8(%rsp)
    lea     (%r12,%rcx), %rdi
    movb    $2, (%rdi)
    inc     %rdi
    mov     8(%rbx), %rsi
    QUIC_VPUT_WIRE 16
    xor     %esi, %esi
    cmpq    $SPACE_APP, 16(%rbp)
    jne     1f
    mov     8(%rbp), %rsi
    sub     (SP_RECV_TIME - SP_RANGES)(%rbx), %rsi
    jae     12f
    xor     %esi, %esi
12: shr     $3, %rsi
    cmp     $0x3FFFFFFF, %rsi
    jbe     1f
    mov     $0x3FFFFFFF, %esi
1:  mov     %rax, %rdi
    QUIC_VPUT_WIRE 16
    mov     %rax, %rdi
    mov     8(%rsp), %rsi
    QUIC_VPUT_WIRE 16
    mov     8(%rbx), %rsi
    sub     (%rbx), %rsi
    mov     %rax, %rdi
    QUIC_VPUT_WIRE 16
2:  cmpq    $0, 8(%rsp)
    jz      3f
    mov     (%rbx), %rsi
    add     $16, %rbx
    sub     8(%rbx), %rsi
    sub     $2, %rsi
    mov     %rax, %rdi
    QUIC_VPUT_WIRE 16
    mov     8(%rbx), %rsi
    sub     (%rbx), %rsi
    mov     %rax, %rdi
    QUIC_VPUT_WIRE 16
    decq    8(%rsp)
    jmp     2b
3:  sub     %r12, %rax
    jmp     9f
8:  xor     %eax, %eax
9:  mov     %rax, (%r13)
    xor     %eax, %eax
    LEAVE   0, 16, 2
END_FUNCTION quic_ack_frame

/*
 * quic_app_pending(state, connection_offset, mode, pending) -> QUIC_OK.
 * Mode zero preserves the delayed ACK heuristic. Other modes report
 * Application frame work eligible independent of packet admission.
 */
LOCAL_FUNCTION quic_app_pending
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    add     %rdi, %rsi                      /* connection */
    mov     (%rdx), %rdx                    /* mode */
    test    %rdx, %rdx
    jz      0f
    cmpq    $CS_ACTIVE, C_STATE(%rsi)
    jne     8f
    mov     (C_SPACES + SPACE_APP * SP_SIZE + SP_FLAGS)(%rsi), %rax
    and     $(SPF_TX | SPF_DISCARDED), %eax
    cmp     $SPF_TX, %eax
    jne     8f
0:  testq   $(CF_DONE_FRAME | CF_MAX_DATA | CF_MAX_STREAMS | CF_PING | CF_CHALLENGE), C_FLAGS(%rsi)
    jnz     7f
    cmpq    $NONE, C_RETIRE_SEQ(%rsi)
    jne     7f
    add     ST_STREAM_OFF(%rdi), %rdi       /* stream table */
    mov     C_STREAM_HEAD(%rsi), %r8
1:  cmp     $NONE, %r8
    je      8f
    imul    $S_SIZE, %r8, %r9
    add     %rdi, %r9                      /* stream record */
    mov     S_NEXT(%r9), %r8
    cmpq    $NONE, S_ID(%r9)
    je      1b
    mov     S_FLAGS(%r9), %r10
    test    $(SF_RESET_SEND | SF_STOP_SEND), %r10d
    jnz     7f
    test    %rdx, %rdx
    jz      4f
    test    $SF_MSD, %r10d
    jz      2f
    test    $SF_RX_DONE, %r10d
    jz      7f
2:  test    $SF_RESET, %r10d
    jnz     1b
    testb   $0xFF, S_NLOST(%r9)
    jnz     7f
    mov     S_SENT(%r9), %r11
    cmp     S_WRITTEN(%r9), %r11
    je      3f
    ja      1b
    cmp     S_TX_MAX(%r9), %r11
    jae     1b
    mov     C_TX_SENT(%rsi), %rax
    cmp     C_TX_MAX(%rsi), %rax
    jb      7f
    jmp     1b
3:  test    $SF_FIN_LOST, %r10d
    jnz     7f
    jmp     5f
4:  test    $(SF_MSD | SF_FIN_LOST), %r10d
    jnz     7f
    testb   $0xFF, S_NLOST(%r9)
    jnz     7f
    mov     S_SENT(%r9), %r11
    cmp     S_WRITTEN(%r9), %r11
    jb      7f
5:  and     $(SF_FIN_WANT | SF_FIN_SENT), %r10d
    cmp     $SF_FIN_WANT, %r10d
    jne     1b
7:  movq    $1, (%rcx)
    xor     %eax, %eax
    ret
8:  movq    $0, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_app_pending

.macro OUT_GATE need=1
    movq    $\need, 48(%rsp)
    mov     %rbx, %rdi
    lea     PK_FLAGS(%r14), %rsi
    lea     112(%rsp), %rdx
    lea     48(%rsp), %rcx
    lea     56(%rsp), %r8
    call    quic_may_elicit
    mov     56(%rsp), %rax
.endm

.macro APP_FIELD field
    mov     \field(%rbx), %rax
    mov     %rax, (%rsp)
    mov     %rsp, %rdi
    lea     8(%rsp), %rsi
    lea     16(%rsp), %rdx
    call    quic_vput
    test    %eax, %eax
    jz      97f
    ud2
97: mov     %r12, %rdi
    lea     24(%rsp), %rsi
    mov     16(%rsp), %rcx
    rep movsb
    mov     %rdi, %r12
.endm

/*
 * quic_app_frames(state, request, packet, output, advance) -> QUIC_OK
 * Request words: connection offset, space flags, room, skip.
 * Send pending controls, then visit each stream in connection order.
 */
LOCAL_FUNCTION quic_app_frames
    ENTER   0, 80
    mov     %rdi, %r15
    mov     %rdx, %r14
    mov     %r8, 96(%rsp)
    mov     24(%rsi), %r12
    add     %rcx, %r12
    mov     %r12, 104(%rsp)
    mov     16(%rsi), %r13
    add     %r12, %r13
    mov     8(%rsi), %rax
    mov     %rax, 112(%rsp)
    mov     (%rsi), %rbx
    add     %r15, %rbx
    movq    $8, 8(%rsp)
    /* HANDSHAKE_DONE. A one-past-end address of zero still permits the last byte. */
    testq   $CF_DONE_FRAME, C_FLAGS(%rbx)
    jz      1f
    cmp     %r13, %r12
    je      1f
    OUT_GATE 1
    test    %rax, %rax
    jz      1f
    movb    $0x1E, (%r12)
    inc     %r12
    andq    $~CF_DONE_FRAME, C_FLAGS(%rbx)
    ADD_SIMPLE_REF FR_DONE
    lea     PK_FLAGS(%r14), %rdi
    call    quic_elicit
1:  /* PATH_RESPONSE */
    testq   $CF_CHALLENGE, C_FLAGS(%rbx)
    jz      2f
    mov     %r13, %rax
    sub     %r12, %rax
    cmp     $9, %rax
    jb      2f
    OUT_GATE 0
    test    %rax, %rax
    jz      2f
    movb    $0x1B, (%r12)
    mov     C_CHALLENGE(%rbx), %rax
    mov     %rax, 1(%r12)
    add     $9, %r12
    andq    $~CF_CHALLENGE, C_FLAGS(%rbx)
    lea     PK_FLAGS(%r14), %rdi
    call    quic_elicit
2:  /* RETIRE_CONNECTION_ID */
    mov     C_RETIRE_SEQ(%rbx), %rax
    mov     %rax, 64(%rsp)
    cmp     $-1, %rax
    je      3f
    mov     %r13, %rax
    sub     %r12, %rax
    cmp     $9, %rax
    jb      3f
    OUT_GATE 1
    test    %rax, %rax
    jz      3f
    movb    $0x19, (%r12)
    inc     %r12
    APP_FIELD C_RETIRE_SEQ
    movq    $NONE, C_RETIRE_SEQ(%rbx)
    mov     64(%rsp), %rcx
    ADD_SIMPLE_REF FR_RETIRE, %rcx
    lea     PK_FLAGS(%r14), %rdi
    call    quic_elicit
3:  /* MAX_DATA */
    testq   $CF_MAX_DATA, C_FLAGS(%rbx)
    jz      4f
    mov     %r13, %rax
    sub     %r12, %rax
    cmp     $9, %rax
    jb      4f
    OUT_GATE 1
    test    %rax, %rax
    jz      4f
    movb    $0x10, (%r12)
    inc     %r12
    APP_FIELD C_RX_MAX
    andq    $~CF_MAX_DATA, C_FLAGS(%rbx)
    ADD_SIMPLE_REF FR_MAX_DATA
    lea     PK_FLAGS(%r14), %rdi
    call    quic_elicit
4:  /* MAX_STREAMS */
    testq   $CF_MAX_STREAMS, C_FLAGS(%rbx)
    jz      5f
    mov     %r13, %rax
    sub     %r12, %rax
    cmp     $9, %rax
    jb      5f
    OUT_GATE 1
    test    %rax, %rax
    jz      5f
    movb    $0x12, (%r12)
    inc     %r12
    APP_FIELD C_PEER_MAX
    andq    $~CF_MAX_STREAMS, C_FLAGS(%rbx)
    ADD_SIMPLE_REF FR_MAX_STREAMS
    lea     PK_FLAGS(%r14), %rdi
    call    quic_elicit
5:  /* The streams, in list order. */
    mov     C_STREAM_HEAD(%rbx), %rax
    mov     %rax, 64(%rsp)
6:  mov     64(%rsp), %rdi
    cmp     $-1, %rdi
    je      9f
    STREAM_PTR 0, 48
    mov     S_NEXT(%rax), %rcx
    mov     %rcx, 64(%rsp)
    cmpq    $-1, S_ID(%rax)
    je      6b
    sub     %r15, %rax
    mov     %rax, 8(%rsp)
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 16(%rsp)
    mov     112(%rsp), %rax
    mov     %rax, 24(%rsp)
    mov     %r13, %rax
    sub     %r12, %rax
    mov     %rax, 32(%rsp)
    mov     %r12, %rax
    and     $7, %eax
    mov     %rax, 40(%rsp)
    mov     %r15, %rdi
    lea     8(%rsp), %rsi
    mov     %r14, %rdx
    mov     %r12, %rcx
    and     $-8, %rcx
    lea     48(%rsp), %r8
    call    quic_stream_out
    add     48(%rsp), %r12
    jmp     6b
9:  sub     104(%rsp), %r12
    mov     96(%rsp), %rax
    mov     %r12, (%rax)
    xor     %eax, %eax
    LEAVE   0, 80
END_FUNCTION quic_app_frames
    .space  80, 0  /* Keep following linked helpers at their established addresses. */

/* The gate, varint and control-reference arguments occupy private stack
 * slots. Every varint fits the shared eight-byte staging capacity. */

.macro STREAM_REF kind
    movq    $\kind, 40(%rsp)
    lea     40(%rsp), %rdi
    lea     S_GEN(%rbp), %rsi
    lea     88(%rsp), %rdx
    mov     %r14, %rcx
    call    quic_stream_ref
.endm

.macro OUT_FIELD field
    mov     \field(%rbp), %rax
    mov     %rax, (%rsp)
    mov     %rsp, %rdi
    lea     8(%rsp), %rsi
    lea     16(%rsp), %rdx
    call    quic_vput
    test    %eax, %eax
    jz      97f
    ud2
97: mov     %r12, %rdi
    lea     24(%rsp), %rsi
    mov     16(%rsp), %rcx
    rep movsb
    mov     %rdi, %r12
.endm

/*
 * quic_stream_out(state, request, packet, output, advance) -> QUIC_OK
 * Request words: stream offset, connection offset, space flags, room, skip.
 * Emit control frames, retransmissions and fresh data in order. Publish
 * only the length written at output + skip. r12 cursor, r13 end, r14 packet.
 */
LOCAL_FUNCTION quic_stream_out
    ENTER   0, 80
    mov     %rdi, %r15
    mov     %rdx, %r14
    mov     %r8, 96(%rsp)
    mov     32(%rsi), %r12
    add     %rcx, %r12
    mov     %r12, 104(%rsp)
    mov     24(%rsi), %r13
    add     %r12, %r13
    mov     16(%rsi), %rax
    mov     %rax, 112(%rsp)
    mov     8(%rsi), %rbx
    add     %r15, %rbx
    mov     (%rsi), %rbp
    add     %r15, %rbp
    mov     %rbp, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    lea     ST_STREAM_OFF(%r15), %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    quic_stream_index
    mov     40(%rsp), %rax
    mov     %rax, 88(%rsp)
    movq    $8, 8(%rsp)
    /* RESET_STREAM: id, our code, the final size (the bytes written) */
    testq   $SF_RESET_SEND, S_FLAGS(%rbp)
    jz      1f
    mov     %r13, %rax
    sub     %r12, %rax
    cmp     $25, %rax
    jb      1f
    OUT_GATE
    test    %rax, %rax
    jz      1f
    movb    $0x04, (%r12)
    inc     %r12
    OUT_FIELD S_ID
    OUT_FIELD S_APP_CODE
    OUT_FIELD S_SENT
    andq    $~SF_RESET_SEND, S_FLAGS(%rbp)
    STREAM_REF FR_RESET
    lea     PK_FLAGS(%r14), %rdi
    call    quic_elicit
1:  testq   $SF_STOP_SEND, S_FLAGS(%rbp)    /* STOP_SENDING */
    jz      2f
    mov     %r13, %rax
    sub     %r12, %rax
    cmp     $17, %rax
    jb      2f
    OUT_GATE
    test    %rax, %rax
    jz      2f
    movb    $0x05, (%r12)
    inc     %r12
    OUT_FIELD S_ID
    OUT_FIELD S_APP_CODE
    andq    $~SF_STOP_SEND, S_FLAGS(%rbp)
    STREAM_REF FR_STOP
    lea     PK_FLAGS(%r14), %rdi
    call    quic_elicit
2:  mov     S_FLAGS(%rbp), %rax             /* MAX_STREAM_DATA */
    test    $SF_MSD, %rax
    jz      3f
    test    $SF_RX_DONE, %rax
    jnz     21f
    mov     %r13, %rax
    sub     %r12, %rax
    cmp     $17, %rax
    jb      3f
    OUT_GATE
    test    %rax, %rax
    jz      3f
    movb    $0x11, (%r12)
    inc     %r12
    OUT_FIELD S_ID
    OUT_FIELD S_RX_MAX
    STREAM_REF FR_MAX_STREAM_DATA
    lea     PK_FLAGS(%r14), %rdi
    call    quic_elicit
21: andq    $~SF_MSD, S_FLAGS(%rbp)
3:  testq   $SF_RESET, S_FLAGS(%rbp)        /* no data after our reset */
    jnz     9f
4:  testb   $0xFF, S_NLOST(%rbp)            /* lost ranges */
    jz      5f
    mov     S_LOST(%rbp), %rdi
    mov     (S_LOST + 8)(%rbp), %rdx
    sub     %rdi, %rdx
    xor     %esi, %esi
    xor     %eax, %eax
    jmp     70f
71: test    %rax, %rax
    jz      9f
    add     S_LOST(%rbp), %rax
    mov     %rax, S_LOST(%rbp)
    cmp     (S_LOST + 8)(%rbp), %rax
    jb      4b
    lea     S_NLOST(%rbp), %rdi
    movq    $0, 32(%rsp)
    movq    $S_LOST_CAP, 40(%rsp)
    lea     32(%rsp), %rsi
    call    quic_ranges_remove
    jmp     4b
5:  testq   $SF_FIN_LOST, S_FLAGS(%rbp)     /* a FIN to send again */
    jz      6f
    mov     S_SENT(%rbp), %rax
    cmp     S_WRITTEN(%rbp), %rax
    jb      6f
    mov     S_WRITTEN(%rbp), %rdi
    mov     $1, %esi
    xor     %edx, %edx
    mov     $1, %eax
    jmp     70f
72: andq    $~SF_FIN_LOST, S_FLAGS(%rbp)
6:  mov     S_SENT(%rbp), %r8               /* new bytes */
    mov     S_WRITTEN(%rbp), %r9
    mov     %r9, %rdx
    sub     %r8, %rdx
    mov     S_TX_MAX(%rbp), %rax
    sub     %r8, %rax
    jae     63f
    xor     %eax, %eax
63: cmp     %rdx, %rax
    jae     64f
    mov     %rax, %rdx
64: mov     C_TX_MAX(%rbx), %rax
    sub     C_TX_SENT(%rbx), %rax
    jae     65f
    xor     %eax, %eax
65: cmp     %rdx, %rax
    jae     66f
    mov     %rax, %rdx
66: xor     %esi, %esi
    mov     S_FLAGS(%rbp), %rax
    test    $SF_FIN_WANT, %al
    jz      61f
    test    $SF_FIN_SENT, %al
    jnz     61f
    lea     (%r8,%rdx), %rcx
    cmp     %r9, %rcx
    sete    %sil                            /* the FIN goes with the last byte */
61: test    %rsi, %rsi
    jnz     62f
    test    %rdx, %rdx
    jz      9f
62: mov     %r8, %rdi
    mov     $2, %eax
70: mov     %eax, 80(%rsp)
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     88(%rsp), %rax
    mov     %rax, 24(%rsp)
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    mov     112(%rsp), %rax
    mov     %rax, 40(%rsp)
    mov     %r13, %rax
    sub     %r12, %rax
    mov     %rax, 48(%rsp)
    mov     %r12, %rax
    and     $7, %eax
    mov     %rax, 56(%rsp)
    mov     %r15, %rdi
    mov     %rbp, %rsi
    mov     %rsp, %rdx
    mov     %r14, %rcx
    mov     %r12, %r8
    and     $-8, %r8
    lea     64(%rsp), %r9
    call    quic_stream_frame
    test    %rax, %rax
    jnz     9f
    mov     72(%rsp), %rdx
    test    %rdx, %rdx
    jz      9f
    add     %rdx, %r12
    mov     64(%rsp), %rax
    cmpl    $0, 80(%rsp)
    je      71b
    cmpl    $1, 80(%rsp)
    je      72b
    add     %rax, S_SENT(%rbp)
    add     %rax, C_TX_SENT(%rbx)
    cmp     16(%rsp), %rax
    jb      9f                              /* not all fit: no FIN yet */
    cmpq    $0, 8(%rsp)
    je      9f
    orq     $SF_FIN_SENT, S_FLAGS(%rbp)
9:  sub     104(%rsp), %r12
    mov     96(%rsp), %rdx
    mov     %r12, (%rdx)
    xor     %eax, %eax
    LEAVE   0, 80
END_FUNCTION quic_stream_out
    .space  59, 0  /* Keep following linked helpers at their established addresses. */

/* Append the stream control reference to the exclusively borrowed packet. */
LOCAL_FUNCTION quic_stream_ref
    UNWIND_END_PROLOGUE
    mov     PK_NREFS(%rcx), %r8
    mov     %r8, %r9
    shl     $4, %r9
    lea     PK_REFS(%rcx,%r9), %r9
    movzbl  (%rdi), %edi
    movzwl  (%rsi), %esi
    shl     $16, %esi
    or      %esi, %edi
    mov     (%rdx), %edx
    shl     $32, %rdx
    or      %rdi, %rdx
    mov     %rdx, 0(%r9)
    movq    $0, 8(%r9)
    add     $1, %r8
    mov     %r8, PK_NREFS(%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_stream_ref

/* quic_stream_frame(state, stream, request, packet, output, report).
 * Request words are offset, FIN, count, slot, connection offset,
 * space flags, room and initial skip in the aligned output.
 * On status zero the report gives payload bytes and total bytes. */
LOCAL_FUNCTION quic_stream_frame
    ENTER   0, 96
    mov     %rdi, %r15                     /* state */
    mov     %rsi, %rbp                     /* stream */
    mov     %rdx, %r13                     /* request */
    mov     %rcx, %rbx                     /* packet */
    mov     %r8, %r12                      /* aligned output */
    mov     %r9, %r14                      /* report */
    movq    $1, 112(%rsp)
    mov     32(%r13), %rdi
    add     %r15, %rdi
    lea     PK_FLAGS(%rbx), %rsi
    lea     40(%r13), %rdx
    lea     112(%rsp), %rcx
    lea     120(%rsp), %r8
    call    quic_may_elicit
    mov     120(%rsp), %rax
    test    %rax, %rax
    jz      8f
    mov     (%r13), %rax
    shr     $48, %rax
    jnz     7f
    mov     8(%r13), %rax
    or      16(%r13), %rax
    jz      8f

    /* The two encoded widths determine how much payload can follow. */
    movq    $8, (%rsp)
    lea     S_ID(%rbp), %rdi
    mov     %rsp, %rsi
    lea     8(%rsp), %rdx
    call    quic_vput
    test    %eax, %eax
    jnz     7f
    mov     %r13, %rdi
    mov     %rsp, %rsi
    lea     24(%rsp), %rdx
    call    quic_vput
    test    %eax, %eax
    jnz     7f
    mov     8(%rsp), %rax
    add     24(%rsp), %rax
    add     $3, %rax
    mov     48(%r13), %rcx
    sub     %rax, %rcx
    jb      6f
    mov     16(%r13), %rdx
    mov     8(%r13), %rsi
    cmp     %rdx, %rcx
    jae     1f
    test    %rcx, %rcx
    jz      6f
    mov     %rcx, %rdx
    xor     %esi, %esi
1:  mov     %rsi, 56(%rsp)
    mov     %rdx, 40(%rsp)
    lea     (%rax,%rdx), %rcx
    mov     %rcx, 120(%rsp)
    mov     56(%r13), %rcx
    add     %rcx, %rax
    mov     %rax, 112(%rsp)
    add     48(%r13), %rcx
    mov     %rcx, 104(%rsp)
    lea     40(%rsp), %rdi
    lea     48(%rsp), %rsi
    call    quic_vput2

    mov     (%r13), %rax
    mov     %rax, 80(%rsp)
    mov     40(%rsp), %rax
    mov     %rax, 88(%rsp)
    mov     ST_SIZE(%r15), %rax
    mov     %rax, 96(%rsp)
    mov     %rbp, %rdi
    mov     %r15, %rsi
    lea     80(%rsp), %rdx
    lea     96(%rsp), %rcx
    mov     %r12, %r8
    call    quic_stream_read
    test    %rax, %rax
    jnz     7f

    /* Publish the header and reference only after queue validation. */
    mov     56(%rsp), %eax
    or      $0x0e, %eax
    mov     56(%r13), %rdi
    add     %r12, %rdi
    mov     %al, (%rdi)
    inc     %rdi
    lea     16(%rsp), %rsi
    mov     8(%rsp), %rcx
    rep movsb
    lea     32(%rsp), %rsi
    mov     24(%rsp), %rcx
    rep movsb
    mov     48(%rsp), %al
    mov     %al, (%rdi)
    mov     49(%rsp), %al
    mov     %al, 1(%rdi)
    movb    $FR_STREAM, 64(%rsp)
    mov     56(%rsp), %al
    mov     %al, 65(%rsp)
    movl    S_GEN(%rbp), %edx
    movw    %dx, 66(%rsp)
    mov     24(%r13), %eax
    mov     %eax, 68(%rsp)
    mov     40(%rsp), %rax
    shl     $48, %rax
    or      (%r13), %rax
    mov     %rax, 72(%rsp)
    mov     %rbx, %rdi
    lea     64(%rsp), %rsi
    call    quic_add_ref
    lea     PK_FLAGS(%rbx), %rdi
    call    quic_elicit
    mov     40(%rsp), %rax
    mov     120(%rsp), %rdx
    jmp     5f
8:  xor     %eax, %eax
    xor     %edx, %edx
5:  mov     %rax, (%r14)
    mov     %rdx, 8(%r14)
    xor     %eax, %eax
    jmp     9f
6:  mov     $1, %eax
    jmp     9f
7:  mov     $2, %eax
9:  LEAVE   0, 96
END_FUNCTION quic_stream_frame
    .space  48, 0  /* Keep following linked helpers at their established addresses. */

/*
 * Validate the linked send queue against the caller's arena extent. A positive
 * chunk length consumes the logical byte budget, even if it is not copied.
 * See the pointer-buffer contract in docs/reference/packets.md.
 */
LOCAL_FUNCTION quic_stream_read
    UNWIND_END_PROLOGUE
    mov     Q_READ_DST_START(%rcx), %rax
    mov     Q_READ_DST_EXTENT(%rcx), %r10
    sub     %rax, %r10
    jb      8f
    mov     Q_READ_COUNT(%rdx), %r9
    cmp     %r9, %r10
    jb      8f
    test    %r9, %r9
    jz      9f
    add     %rax, %r8
    mov     Q_READ_OFFSET(%rdx), %r10
    mov     Q_READ_ARENA_EXTENT(%rcx), %rcx
    mov     S_WRITTEN(%rdi), %rax
    mov     %rax, %rdx
    shr     $62, %rdx
    jnz     7f
    sub     %r10, %rax
    jb      7f
    cmp     %r9, %rax
    jb      7f
    sub     S_Q_BASE(%rdi), %r10
    jb      7f
    add     %r10, %rax                      /* retained byte count */
    cmp     %rax, %rcx
    jb      7f
    sub     $Q_DATA, %rcx
    jb      7f
    mov     S_Q_HEAD(%rdi), %r11
    mov     %rax, %rdi
1:  test    %r11, %r11
    jz      6f
    test    $7, %r11
    jnz     7f
    mov     %rcx, %rax
    sub     %r11, %rax                     /* room after the chunk header */
    jb      7f
    mov     Q_LEN(%rsi,%r11), %rdx
    test    %rdx, %rdx
    jz      7f
    cmp     %rdx, %rax
    jb      7f
    sub     %rdx, %rdi
    jb      7f
    lea     Q_DATA(%rsi,%r11), %rax
    mov     Q_NEXT(%rsi,%r11), %r11
    cmp     %rdx, %r10
    jae     5f
    test    %r9, %r9
    jz      1b
    add     %r10, %rax
    sub     %r10, %rdx
2:  movb    (%rax), %r10b
    movb    %r10b, (%r8)
    add     $1, %rax
    add     $1, %r8
    sub     $1, %r9
    jz      3f
    sub     $1, %rdx
    jnz     2b
3:  xor     %r10d, %r10d
    jmp     1b
5:  sub     %rdx, %r10
    jmp     1b
6:  test    %rdi, %rdi
    jz      9f
7:  mov     $QUIC_INVALID_ARGUMENT, %eax
    ret
8:  mov     $QUIC_BUFFER_TOO_SMALL, %eax
    ret
9:  xor     %eax, %eax
    ret
END_FUNCTION quic_stream_read

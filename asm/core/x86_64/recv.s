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
 * ConnectionId, for its role. rbx the connection. rbp the Initial space,
 * r12 the client keys, r13 the server keys.
 */
.set II_KEYS, 0                         /* InitialKeys, 96 bytes */
.set II_FRAME, 96
LOCAL_FUNCTION quic_initial_install
    ENTER   COPY_LOCALS, II_FRAME
    mov     %rdi, %rsi
    lea     (32 + II_KEYS)(%rsp), %rdi
    call    quic_initial_derive
    lea     C_SPACES(%rbx), %rbp
    lea     (32 + II_KEYS + QUIC_INITIAL_CLIENT)(%rsp), %r12
    lea     (32 + II_KEYS + QUIC_INITIAL_SERVER)(%rsp), %r13
    mov     %r12, %rsi                      /* receive: the peer's keys */
    cmpq    $0, C_ROLE(%rbx)
    jne     1f
    mov     %r13, %rsi
1:  lea     SP_RX_KEYS(%rbp), %rdi
    mov     $QUIC_KEYS_SIZE, %edx
    COPY_BYTES 0, II_FRAME
    mov     %r13, %rsi
    cmpq    $0, C_ROLE(%rbx)
    jne     2f
    mov     %r12, %rsi
2:  lea     SP_TX_KEYS(%rbp), %rdi
    mov     $QUIC_KEYS_SIZE, %edx
    COPY_BYTES 0, II_FRAME
    orq     $(SPF_RX | SPF_TX), SP_FLAGS(%rbp)
    LEAVE   COPY_LOCALS, II_FRAME
END_FUNCTION quic_initial_install

/* quic_cid_put(p, n, cid) -> status: p is aligned; n points to a u64 at most 20. */
LOCAL_FUNCTION quic_cid_put
    mov     (%rsi), %rcx
    mov     %rcx, QUIC_CID_LENGTH(%rdx)
    mov     $0, %eax
    mov     %rax, QUIC_CID_ID(%rdx)
    mov     %rax, (QUIC_CID_ID + 8)(%rdx)
    mov     %rax, (QUIC_CID_ID + 16)(%rdx)
    mov     %rdi, %rsi
    lea     QUIC_CID_ID(%rdx), %rdi
    rep movsb
    ret
END_FUNCTION quic_cid_put

/* Stage the validated wire extent in a dedicated aligned caller stack slot.
 * The count and output pointers already refer to independent extents.
 */
.set CID_PUT_LOCALS, 32
.macro CID_PUT_FROM_WIRE slot
    mov     (%rsi), %rcx
    mov     %rsi, %r9
    mov     %rdi, %rsi
    lea     \slot(%rsp), %rdi
    rep movsb
    lea     \slot(%rsp), %rdi
    mov     %r9, %rsi
    call    quic_cid_put
    movq    $0, \slot(%rsp)
    movq    $0, (\slot + 8)(%rsp)
    movq    $0, (\slot + 16)(%rsp)
.endm

/* ---------------------------------------------------------------- Datagrams */

/*
 * quic_on_datagram(state, event, scratch, actions) -> status: each packet of the datagram in turn (RFC 9000
 * section 12.2): long headers until a short one, which takes the rest.
 * rbp position, r12 end, r13 the datagram size, X23 the event, X24 the
 * connection of the first packet (for the amplification count),
 * X25 the packet start, rbx the connection.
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
    lea     (32 + DG_DCID_LEN)(%rsp), %rsi
    cmpq    $(8), (%rsi)
    jne     98f
    mov     (%rdi), %rax
    mov     %rax, (32 + DG_LOOKUP_CID)(%rsp)
98: lea     (32 + DG_LOOKUP_CID)(%rsp), %rdi
    mov     %r15, %rdx
    lea     (32 + DG_CONN_OFF)(%rsp), %rcx
    call    quic_conn_find
    mov     (32 + DG_CONN_OFF)(%rsp), %rax
    test    %rax, %rax
    je      99f
    add     %r15, %rax
99:
.endm

LOCAL_FUNCTION quic_on_datagram
    ENTER   VGET_FRAME + CID_PUT_LOCALS, DG_FRAME
    cmpq    $QUIC_SCRATCH_SIZE, SC_SIZE(%rdx)
    jb      62f
    mov     %rdi, %r15
    mov     %rdx, %r14
    mov     %rcx, SC_ACTIONS(%r14)
    mov     %rsi, X23(%rsp)
    movq    $0, (32 + DG_WAS_BLOCKED)(%rsp)
    lea     QUIC_EV_DATA(%rsi), %rbp
    mov     QUIC_EV_COUNT(%rsi), %r13
    lea     (%rbp,%r13), %r12
    movq    $0, X24(%rsp)
1:  cmp     %r12, %rbp
    jae     9f
    mov     %rbp, X25(%rsp)
    movzbl  (%rbp), %eax
    test    $0x80, %al
    jz      50f
    /* A long header: the version, the connection IDs. */
    mov     %r12, %rcx
    sub     %rbp, %rcx
    cmp     $7, %rcx
    jb      9f
    mov     1(%rbp), %ecx
    bswap   %ecx
    mov     %rcx, (32 + DG_VERSION)(%rsp)
    movzbl  5(%rbp), %edx
    cmp     $QUIC_CID_MAX, %rdx
    ja      9f
    lea     6(%rbp), %r8
    mov     %r8, (32 + DG_DCID)(%rsp)
    mov     %rdx, (32 + DG_DCID_LEN)(%rsp)
    add     %rdx, %r8
    cmp     %r12, %r8
    jae     9f
    movzbl  (%r8), %r9d
    inc     %r8
    cmp     $QUIC_CID_MAX, %r9
    ja      9f
    mov     %r8, (32 + DG_SCID)(%rsp)
    mov     %r9, (32 + DG_SCID_LEN)(%rsp)
    add     %r9, %r8
    cmp     %r12, %r8
    ja      9f
    mov     %r8, (32 + DG_END)(%rsp)        /* after the SCID: the versions of Version Negotiation */
    cmpq    $0, (32 + DG_VERSION)(%rsp)
    je      40f                             /* Version Negotiation */
    cmpq    $1, (32 + DG_VERSION)(%rsp)
    jne     45f
    shr     $4, %eax
    and     $3, %eax
    mov     %rax, (32 + DG_TYPE)(%rsp)
    cmp     $3, %eax
    je      42f                             /* Retry */
    movq    $0, (32 + DG_TOKEN_LEN)(%rsp)
    test    %eax, %eax
    jnz     2f
    mov     %r8, %rdi                       /* Initial: the token */
    mov     %r12, %rsi
    QUIC_VGET_WIRE (32 + DG_FRAME)
    test    %rax, %rax
    jz      9f
    mov     %r12, %rcx
    sub     %rax, %rcx
    cmp     %rcx, %rdx
    ja      9f
    mov     %rax, (32 + DG_TOKEN)(%rsp)
    mov     %rdx, (32 + DG_TOKEN_LEN)(%rsp)
    lea     (%rax,%rdx), %r8
2:  mov     %r8, %rdi                       /* Length */
    mov     %r12, %rsi
    QUIC_VGET_WIRE (32 + DG_FRAME)
    test    %rax, %rax
    jz      9f
    mov     %r12, %rcx
    sub     %rax, %rcx
    cmp     %rcx, %rdx
    ja      9f
    mov     %rax, (32 + DG_PN_OFF)(%rsp)
    add     %rax, %rdx
    mov     %rdx, (32 + DG_END)(%rsp)
    cmpq    $1, (32 + DG_TYPE)(%rsp)
    je      48f                             /* 0-RTT: dropped */
    /* The connection. */
    mov     (32 + DG_DCID)(%rsp), %rdi
    FIND_DATAGRAM_CONNECTION
    test    %rax, %rax
    jnz     3f
    cmpq    $0, (32 + DG_TYPE)(%rsp)
    jne     48f
    /* The parsed wire extent has already been checked. */
    mov     (32 + DG_DCID)(%rsp), %rsi
    mov     (32 + DG_DCID_LEN)(%rsp), %rcx
    mov     %rcx, (32 + DG_FRAME)(%rsp)
    movq    $0, (32 + DG_FRAME + 8)(%rsp)
    movq    $0, (32 + DG_FRAME + 16)(%rsp)
    movq    $0, (32 + DG_FRAME + 24)(%rsp)
    lea     (32 + DG_FRAME + 8)(%rsp), %rdi
    rep movsb
    mov     X23(%rsp), %rax
    lea     (32 + DG_FRAME)(%rsp), %rdi
    lea     QUIC_EV_SOCKET(%rax), %rsi
    lea     QUIC_EV_ADDR(%rax), %rdx
    mov     %r15, %rcx
    movq    $QUIC_CID_SIZE, (32 + DG_FRAME + QUIC_CID_SIZE)(%rsp)
    lea     (32 + DG_FRAME + QUIC_CID_SIZE)(%rsp), %r8
    lea     (32 + DG_CONN_OFF)(%rsp), %r9
    call    quic_conn_find_odcid
    test    %rax, %rax
    jnz     9f
    mov     (32 + DG_CONN_OFF)(%rsp), %rax
    test    %rax, %rax
    jz      20f
    add     %r15, %rax
    jmp     3f
20:
    lea     (32 + DG_DCID)(%rsp), %rdi
    mov     X23(%rsp), %rsi
    call    quic_accept
    test    %rax, %rax
    jz      9f
3:  mov     %rax, %rbx
    cmpq    $0, X24(%rsp)
    jne     31f
    mov     %rbx, X24(%rsp)
    /* Snapshot before packet processing can validate the credited connection. */
    cmpq    $0, C_ROLE(%rbx)
    je      31f
    testq   $CF_VALIDATED, C_FLAGS(%rbx)
    jnz     31f
    mov     $3, %eax
    mulq    C_RX_BYTES(%rbx)
    mov     C_TX_BYTES(%rbx), %rcx
    xor     %r8d, %r8d
    add     $MAX_DATAGRAM, %rcx
    adc     $0, %r8
    cmp     %rcx, %rax
    sbb     %r8, %rdx
    setb    (32 + DG_WAS_BLOCKED)(%rsp)
31: cmpq    $4, (32 + DG_TYPE)(%rsp)
    je      51f
    cmpq    $0, C_ROLE(%rbx)                /* a client takes the server's connection ID from its first packet */
    jne     32f
    testq   $CF_GOT_PACKET, C_FLAGS(%rbx)
    jnz     32f
    cmpq    $2, (32 + DG_TYPE)(%rsp)
    ja      32f
    lea     C_RCID(%rbx), %rdx
    mov     (32 + DG_SCID)(%rsp), %rdi
    lea     (32 + DG_SCID_LEN)(%rsp), %rsi
    CID_PUT_FROM_WIRE (32 + DG_FRAME + VGET_FRAME)
    lea     C_ISCID(%rbx), %rdx
    mov     (32 + DG_SCID)(%rsp), %rdi
    lea     (32 + DG_SCID_LEN)(%rsp), %rsi
    CID_PUT_FROM_WIRE (32 + DG_FRAME + VGET_FRAME)
32: mov     $SPACE_INITIAL, %esi
    cmpq    $2, (32 + DG_TYPE)(%rsp)
    jne     33f
    mov     $SPACE_HANDSHAKE, %esi
33: mov     %rbx, %rdi
    mov     X25(%rsp), %rdx
    mov     (32 + DG_PN_OFF)(%rsp), %rcx
    sub     %rdx, %rcx
    mov     (32 + DG_END)(%rsp), %r8
    sub     %rdx, %r8
    call    quic_packet_in
    mov     (32 + DG_END)(%rsp), %rbp
    jmp     1b
    /* A short header: our connection ID of 8 bytes, then the rest of the datagram. */
50: mov     %r12, %rcx
    sub     %rbp, %rcx
    cmp     $(1 + 8 + 20), %rcx
    jb      9f
    lea     1(%rbp), %rdi
    movq    $8, (32 + DG_DCID_LEN)(%rsp)
    FIND_DATAGRAM_CONNECTION
    test    %rax, %rax
    jz      9f
    movq    $4, (32 + DG_TYPE)(%rsp)        /* internal dispatch value for a short header */
    jmp     3b
51: mov     %rbx, %rdi
    mov     $SPACE_APP, %esi
    mov     %rbp, %rdx
    mov     $9, %ecx
    mov     %r12, %r8
    sub     %rbp, %r8
    call    quic_packet_in
    jmp     9f
40: mov     (32 + DG_DCID)(%rsp), %rdi      /* Version Negotiation, for a client */
    FIND_DATAGRAM_CONNECTION
    test    %rax, %rax
    jz      9f
    mov     %rax, %rsi
    mov     (32 + DG_END)(%rsp), %rdi
    mov     %r12, %rax
    sub     %rdi, %rax
    mov     %rax, (32 + DG_PN_OFF)(%rsp)
    mov     %rdi, %rax
    and     $7, %eax
    mov     %rax, (32 + DG_END)(%rsp)
    and     $-8, %rdi
    lea     (32 + DG_PN_OFF)(%rsp), %rdx
    call    quic_on_vn
    jmp     9f
42: mov     (32 + DG_DCID)(%rsp), %rdi      /* Retry, for a client */
    FIND_DATAGRAM_CONNECTION
    test    %rax, %rax
    jz      9f
    mov     %rax, %rbx
    mov     X25(%rsp), %rdi
    mov     %r12, %rsi
    sub     %rdi, %rsi
    mov     (32 + DG_SCID)(%rsp), %rdx
    mov     (32 + DG_SCID_LEN)(%rsp), %rcx
    call    quic_on_retry
    jmp     9f
45: CFG     %rax, QUIC_CFG_FLAGS            /* another version: Version Negotiation from a server */
    test    $QUIC_CFG_ACCEPT, %al
    jz      9f
    cmp     $1200, %r13
    jb      9f
    mov     (32 + DG_DCID)(%rsp), %rdi
    FIND_DATAGRAM_CONNECTION
    test    %rax, %rax
    jnz     9f
    lea     (32 + DG_DCID)(%rsp), %rdi
    mov     X23(%rsp), %rsi
    call    quic_send_vn
    jmp     9f
48: mov     (32 + DG_END)(%rsp), %rbp       /* skip the packet */
    jmp     1b
9:  mov     X24(%rsp), %rbx
    test    %rbx, %rbx
    jz      61f
    add     %r13, C_RX_BYTES(%rbx)
    cmpb    $0, (32 + DG_WAS_BLOCKED)(%rsp)
    je      61f
    cmpq    $CS_CLOSING, C_STATE(%rbx)
    jae     61f
    testq   $CF_VALIDATED, C_FLAGS(%rbx)
    jnz     60f
    mov     $3, %eax
    mulq    C_RX_BYTES(%rbx)
    mov     C_TX_BYTES(%rbx), %rcx
    xor     %r8d, %r8d
    add     $MAX_DATAGRAM, %rcx
    adc     $0, %r8
    cmp     %rcx, %rax
    sbb     %r8, %rdx
    jb      61f
60: /* The normal same-step timer sweep owns expiry, including an overdue PTO. */
    mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    call    quic_set_loss_timer
61: xor     %eax, %eax
    jmp     63f
62: mov     $QUIC_BUFFER_TOO_SMALL, %eax
63: LEAVE   VGET_FRAME + CID_PUT_LOCALS, DG_FRAME
END_FUNCTION quic_on_datagram

/*
 * quic_accept(header, event) -> a new server connection for the first Initial
 * of a client, or 0: the server accepts, the datagram is at least 1200 bytes,
 * the Destination Connection ID is at least 8 bytes, and a slot is free.
 * header: the DG_* fields. rbp header, r12 event.
 */
LOCAL_FUNCTION quic_accept
    ENTER   COPY_LOCALS + CID_PUT_LOCALS
    mov     %rdi, %rbp
    mov     %rsi, %r12
    CFG     %rax, QUIC_CFG_FLAGS
    test    $QUIC_CFG_ACCEPT, %al
    jz      8f
    cmpq    $1200, QUIC_EV_COUNT(%r12)
    jb      8f
    cmpq    $8, DG_DCID_LEN(%rbp)
    jb      8f
    movq    $1, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    quic_conn_new
    mov     40(%rsp), %rax
    test    %rax, %rax
    jz      8f
    lea     (%r15,%rax), %rbx
    mov     QUIC_EV_SOCKET(%r12), %rax
    mov     %rax, C_SOCKET(%rbx)
    lea     C_ADDR(%rbx), %rdi
    lea     QUIC_EV_ADDR(%r12), %rsi
    mov     $QUIC_ADDR_SIZE, %edx
    COPY_BYTES 0
    lea     C_ODCID(%rbx), %rdx
    mov     DG_DCID(%rbp), %rdi
    lea     DG_DCID_LEN(%rbp), %rsi
    CID_PUT_FROM_WIRE (32 + COPY_LOCALS)
    lea     C_RCID(%rbx), %rdx
    mov     DG_SCID(%rbp), %rdi
    lea     DG_SCID_LEN(%rbp), %rsi
    CID_PUT_FROM_WIRE (32 + COPY_LOCALS)
    lea     C_ISCID(%rbx), %rdx
    mov     DG_SCID(%rbp), %rdi
    lea     DG_SCID_LEN(%rbp), %rsi
    CID_PUT_FROM_WIRE (32 + COPY_LOCALS)
    lea     C_ODCID(%rbx), %rdi
    call    quic_initial_install
    mov     C_TLS(%rbx), %rax
    movq    $TS_WAIT_CH, T_STAGE(%r15,%rax)
    mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    lea     (ST_CONFIG + QUIC_CFG_KEEP_ALIVE)(%r15), %rdx
    call    quic_idle_reset
    mov     %rbx, %rax
    jmp     9f
8:  xor     %eax, %eax
9:  LEAVE   COPY_LOCALS + CID_PUT_LOCALS
END_FUNCTION quic_accept

/*
 * quic_send_vn(header, event): a Version Negotiation packet back to a client
 * that offered another version (RFC 9000 section 6.1): the connection IDs
 * swapped, version 1 the only one listed. header: the DG_* fields.
 * rbp header, r12 event, r13 the length, X23 the action, X24 its data.
 */
LOCAL_FUNCTION quic_send_vn
    ENTER   COPY_LOCALS + 32
    mov     %rdi, %rbp
    mov     %rsi, %r12
    mov     DG_DCID_LEN(%rbp), %r13
    add     DG_SCID_LEN(%rbp), %r13
    add     $11, %r13                       /* first byte, version, two lengths, one version */
    lea     (QUIC_ACT_DATA + 7)(%r13), %rsi
    and     $-8, %rsi
    mov     $QUIC_ACTION_SEND, %edi
    APPEND_ACTION (32 + COPY_LOCALS), 9f
    mov     %rax, X23(%rsp)
    mov     QUIC_EV_SOCKET(%r12), %rcx
    mov     %rcx, QUIC_ACT_SOCKET(%rax)
    lea     QUIC_ACT_ADDR(%rax), %rdi
    lea     QUIC_EV_ADDR(%r12), %rsi
    mov     $QUIC_ADDR_SIZE, %edx
    COPY_BYTES 0
    mov     X23(%rsp), %rax
    mov     %r13, QUIC_ACT_COUNT(%rax)
    lea     QUIC_ACT_DATA(%rax), %rdi
    mov     %rdi, X24(%rsp)
    mov     $1, %esi
    call    quic_random
    mov     X24(%rsp), %rax
    orb     $0x80, (%rax)
    movl    $0, 1(%rax)
    mov     DG_SCID_LEN(%rbp), %rdx
    movb    %dl, 5(%rax)
    lea     6(%rax), %rdi
    mov     DG_SCID(%rbp), %rsi
    COPY_BYTES 0
    mov     DG_DCID_LEN(%rbp), %rdx
    movb    %dl, (%rax)
    lea     1(%rax), %rdi
    mov     DG_DCID(%rbp), %rsi
    COPY_BYTES 0
    movl    $0x01000000, (%rax)             /* version 1, big endian */
9:  LEAVE   COPY_LOCALS + 32
END_FUNCTION quic_send_vn

/*
 * quic_on_vn(datagram, conn, extent) -> status. The two extent words are
 * the list byte count and the byte offset from the aligned datagram slice.
 * Abandon an eligible dial when the complete list omits v1.
 */
LOCAL_FUNCTION quic_on_vn
    UNWIND_END_PROLOGUE
    add     8(%rdx), %rdi
    mov     (%rdx), %rdx
    test    %rdx, %rdx
    jz      9f
    test    $3, %dl
    jnz     9f
    cmpq    $0, C_ROLE(%rsi)
    jne     9f
    cmpq    $CS_HANDSHAKE, C_STATE(%rsi)
    jne     9f
    mov     C_FLAGS(%rsi), %rcx
    test    $(CF_RETRIED | CF_GOT_PACKET), %ecx
    jnz     9f
1:  cmpl    $0x01000000, (%rdi)
    je      9f
    add     $4, %rdi
    sub     $4, %rdx
    jnz     1b
    or      $CF_GONE, %rcx
    and     $~CF_CLOSE_FRAME, %rcx
    mov     %rcx, C_FLAGS(%rsi)
    movq    $CS_DRAINING, C_STATE(%rsi)
    movq    $0, C_ERROR(%rsi)
    movq    $QUIC_ERR_VERSION, C_REASON(%rsi)
    movq    $0, C_PTO_COUNT(%rsi)
    movq    $-1, C_LOSS_AT(%rsi)
    movq    $0, C_CLOSE_AT(%rsi)
    movq    $-1, C_PING_AT(%rsi)
9:  xor     %eax, %eax
    ret
END_FUNCTION quic_on_vn

/*
 * quic_on_retry(packet, n, scid, scid_len): a Retry for a client before any
 * other packet of the server, once (RFC 9000 section 17.2.5): with a valid
 * integrity tag, the server's connection ID and the token are taken, the
 * Initial keys change, and the ClientHello goes again in new Initial packets.
 * rbx the connection.
 * rbp packet, r12 n, r13 scid, X23 scid length, X24 the pseudo-packet then
 * the token, X25 the Retry without its tag, then the token length.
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
    mov     %rdi, %rbp
    mov     %rsi, %r12
    mov     %rdx, %r13
    mov     %rcx, X23(%rsp)
    cmpq    $0, C_ROLE(%rbx)
    jne     9f
    testq   $(CF_GOT_PACKET | CF_RETRIED), C_FLAGS(%rbx)
    jnz     9f
    lea     (%r13,%rcx), %rax               /* the token: after the SCID, up to the tag */
    lea     -16(%rbp,%r12), %rdx
    cmp     %rdx, %rax
    jae     9f                              /* no token */
    lea     -16(%r12), %rax
    cmp     $W_SEALED_MAX, %rax
    ja      9f
    /* The pseudo-packet in the packet buffer of the scratch: ODCID, then the Retry without its tag. */
    lea     SC_PKT_BUF(%r14), %rax
    mov     %rax, X24(%rsp)
    lea     -16(%r12), %rcx
    mov     %rcx, X25(%rsp)
    mov     (C_ODCID + QUIC_CID_LENGTH)(%rbx), %rdx
    lea     1(%rcx,%rdx), %r8
    BYTELIST %rax, 0, 1776, %r8
    movb    %dl, QUIC_BL_FIXED(%rax)
    lea     (QUIC_BL_FIXED + 1)(%rax), %rdi
    lea     (C_ODCID + QUIC_CID_ID)(%rbx), %rsi
    COPY_BYTES SPACE_PTR_LOCALS, RY_FRAME
    mov     %rax, %rdi
    mov     %rbp, %rsi
    mov     X25(%rsp), %rdx
    COPY_BYTES SPACE_PTR_LOCALS, RY_FRAME
    xor     %eax, %eax
    BYTELIST %rsp, (32 + RY_PLAIN), 24, %rax
    movq    $40, (32 + RY_SEALED)(%rsp)
    lea     508b(%rip), %rax                /* the Retry nonce and key, in keys.s */
    mov     (%rax), %rcx
    movl    8(%rax), %edx
    mov     %rcx, (32 + RY_NONCE)(%rsp)
    mov     %rdx, (32 + RY_NONCE + 8)(%rsp)
    lea     507b(%rip), %rdi
    lea     (32 + RY_NONCE)(%rsp), %rsi
    lea     (32 + RY_PLAIN)(%rsp), %rdx
    mov     X24(%rsp), %rcx
    lea     (32 + RY_SEALED)(%rsp), %r8
    CALL_GLOBAL crypto_aes128_gcm_ae
    lea     (32 + RY_SEALED + 24)(%rsp), %rdi
    mov     X25(%rsp), %rsi
    add     %rbp, %rsi
    STAGE_EQUAL %rsi, 16, RY_WIRE
    EQUAL_BYTES 16, RY_EQUAL
    test    %rax, %rax
    CLEAR_EQUAL 16, RY_WIRE
    CLEAR_EQUAL 16, (RY_SEALED + 24)
    jz      9f
    /* Valid: the new connection ID, the token, new Initial keys. */
    orq     $CF_RETRIED, C_FLAGS(%rbx)
    lea     C_RSCID(%rbx), %rdx
    mov     %r13, %rdi
    lea     X23(%rsp), %rsi
    CID_PUT_FROM_WIRE (32 + RY_FRAME + SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS)
    lea     C_RCID(%rbx), %rdx
    mov     %r13, %rdi
    lea     X23(%rsp), %rsi
    CID_PUT_FROM_WIRE (32 + RY_FRAME + SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS)
    mov     %r13, %rax                      /* the token */
    add     X23(%rsp), %rax
    mov     %rax, X24(%rsp)
    lea     -16(%rbp,%r12), %rcx
    sub     %rax, %rcx
    mov     %rcx, X25(%rsp)
    mov     %rcx, %rdi
    HEAP_ALLOC SPACE_PTR_LOCALS + COPY_LOCALS, RY_FRAME
    test    %rax, %rax
    jz      9f
    mov     %rax, C_TOKEN(%rbx)
    mov     X25(%rsp), %rcx
    mov     %rcx, C_TOKEN_LEN(%rbx)
    lea     (%r15,%rax), %rdi
    mov     X24(%rsp), %rsi
    mov     X25(%rsp), %rdx
    COPY_BYTES SPACE_PTR_LOCALS, RY_FRAME
    lea     C_RCID(%rbx), %rdi
    call    quic_initial_install
    mov     %rbx, %rax                      /* retire the old Initial transmissions before resending */
    sub     %r15, %rax
    mov     %rax, (32 + RY_FRAME + QDS_CONN)(%rsp)
    movq    $SPACE_INITIAL, (32 + RY_FRAME + QDS_SPACE)(%rsp)
    mov     %r15, %rdi
    lea     (32 + RY_FRAME)(%rsp), %rsi
    call    quic_drop_space_records
    mov     $SPACE_INITIAL, %esi
    SPACE_PTR 0, RY_FRAME
    movq    $0, SP_CTX_SENT(%rax)
    movq    $0, C_PTO_COUNT(%rbx)
    mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    call    quic_set_loss_timer
9:  LEAVE   SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS + CID_PUT_LOCALS, RY_FRAME
END_FUNCTION quic_on_retry

/* ---------------------------------------------------------------- Packets */

/*
 * quic_packet_in(conn, space, packet, pn_offset, n): one packet of a
 * datagram: opened with the keys of its space (the next or the previous key
 * phase for a 1-RTT packet), checked, its packet number recorded, and its
 * frames handled. A packet that does not open is dropped; a 1-RTT one may be
 * a stateless reset.
 * rbx conn, rbp space, r12 packet, r13 pn offset then pn, X23 n, X24 the space record.
 */
.set PK_WIRE, 16
.set PK_FRAME, 32
LOCAL_FUNCTION quic_packet_in
    ENTER   SPACE_PTR_LOCALS, PK_FRAME, 2
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, X23(%rsp)
    mov     %rbp, %rsi
    SPACE_PTR 0, PK_FRAME
    mov     %rax, X24(%rsp)
    cmpq    $CS_DRAINING, C_STATE(%rbx)
    jae     9f
    mov     SP_FLAGS(%rax), %rcx
    test    $SPF_RX, %cl
    jz      9f
    test    $SPF_DISCARDED, %cl
    jnz     9f
    cmpq    $(W_HEADER_MAX + W_SEALED_MAX), X23(%rsp)
    ja      9f
    lea     SP_RX_KEYS(%rax), %rdi
    mov     X23(%rsp), %rsi
    mov     X24(%rsp), %rdx
    call    quic_try_open
    test    %rax, %rax
    jz      5f
    cmp     $SPACE_APP, %rbp                /* 1-RTT: another key phase? */
    jne     4f
    movzbl  SC_PKT_BUF(%r14), %eax
    shr     $2, %eax
    and     $1, %eax
    cmp     C_KEY_PHASE(%rbx), %rax
    je      4f
    lea     C_NEXT_RX(%rbx), %rdi
    mov     X23(%rsp), %rsi
    mov     X24(%rsp), %rdx
    call    quic_try_open
    test    %rax, %rax
    jnz     2f
    mov     SC_PKT_RESULT(%r14), %rax       /* the next phase must be newer than the current one */
    mov     C_PHASE_PN(%rbx), %rcx
    cmp     $-1, %rcx
    je      1f
    cmp     %rcx, %rax
    jbe     2f
1:  call    quic_key_update                 /* the peer moved to the next key phase */
    mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    call    quic_phase_start
    mov     SC_PKT_RESULT(%r14), %rax
    mov     %rax, C_PHASE_PN(%rbx)
    jmp     5f
2:  mov     C_PREV_UNTIL(%rbx), %rax        /* a late packet of the previous phase */
    cmp     $-1, %rax
    je      4f
    cmp     %rax, ST_NOW(%r15)
    jae     4f
    lea     C_PREV_RX(%rbx), %rdi
    mov     X23(%rsp), %rsi
    mov     X24(%rsp), %rdx
    call    quic_try_open
    test    %rax, %rax
    jz      5f
4:  cmp     $SPACE_APP, %rbp                /* a stateless reset? (RFC 9000 section 10.3.1) */
    jne     9f
    testq   $CF_RESET_TOKEN, C_FLAGS(%rbx)
    jz      9f
    mov     X23(%rsp), %rdi
    lea     -16(%r12,%rdi), %rdi
    lea     C_RCID_TOKEN(%rbx), %rsi
    STAGE_EQUAL %rdi, 16, PK_WIRE
    EQUAL_BYTES 16
    test    %rax, %rax
    CLEAR_EQUAL 16, PK_WIRE
    jz      9f
    movq    $QUIC_ERR_RESET, C_REASON(%rbx)
    mov     %rbx, %rdi
    movq    $0, 32(%rsp)
    lea     ST_NOW(%r15), %rsi
    lea     32(%rsp), %rdx
    call    quic_conn_drain
    jmp     9f
5:  /* Opened: the reserved bits, duplicates, then the frames. */
    movzbl  SC_PKT_BUF(%r14), %eax
    mov     $0x18, %ecx
    test    $0x80, %al
    jz      51f
    mov     $0x0C, %ecx
51: test    %ecx, %eax
    jz      6f
    movq    $ERR_PROTOCOL, 32(%rsp)
    movq    $QUIC_ERR_PROTOCOL, 40(%rsp)
    mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    lea     32(%rsp), %rdx
    lea     40(%rsp), %rcx
    call    quic_conn_close
    jmp     9f
6:  cmpq    $CS_CLOSING, C_STATE(%rbx)
    jne     61f
    orq     $CF_CLOSE_FRAME, C_FLAGS(%rbx)  /* closing: answer with CONNECTION_CLOSE again */
    jmp     9f
61: mov     SC_PKT_RESULT(%r14), %r13       /* the packet number */
    mov     X24(%rsp), %rdi
    lea     SC_PKT_RESULT(%r14), %rsi
    lea     32(%rsp), %rdx
    call    quic_recv_pn
    test    %rax, %rax
    jnz     9f
    cmpq    $0, 32(%rsp)
    jne     9f
    mov     X24(%rsp), %rax
    mov     SP_LARGEST_RECV(%rax), %rcx
    cmp     $-1, %rcx
    je      7f
    cmp     %r13, %rcx
    jae     71f
7:  mov     %r13, SP_LARGEST_RECV(%rax)
    mov     ST_NOW(%r15), %rcx
    mov     %rcx, SP_RECV_TIME(%rax)
71: mov     C_FLAGS(%rbx), %rax
    or      $CF_GOT_PACKET, %rax
    and     $~CF_ELICIT_SENT, %rax
    mov     %rax, C_FLAGS(%rbx)
    mov     (SC_PKT_RESULT + 8)(%r14), %rdi
    lea     SC_PKT_BUF(%r14,%rdi), %rdi
    mov     (SC_PKT_RESULT + 16)(%r14), %rsi
    mov     %rbp, %rdx
    call    quic_frames
    test    %rax, %rax
    jz      72f
    cmp     $-1, %rax
    je      9f                              /* CONNECTION_CLOSE: draining */
    mov     %rax, 32(%rsp)
    movq    $QUIC_ERR_PROTOCOL, 40(%rsp)
    mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    lea     32(%rsp), %rdx
    lea     40(%rsp), %rcx
    call    quic_conn_close
    jmp     9f
72: test    $1, %dl                         /* ack-eliciting: an ACK is due */
    jz      74f
    mov     X24(%rsp), %rax
    mov     SP_ACK_COUNT(%rax), %rcx
    inc     %rcx
    mov     %rcx, SP_ACK_COUNT(%rax)
    cmp     $SPACE_APP, %rbp
    jne     73f
    cmp     $2, %rcx
    jae     73f
    mov     ST_NOW(%r15), %rcx
    add     $25000, %rcx                    /* our max_ack_delay */
    cmp     SP_ACK_AT(%rax), %rcx
    jae     74f
    mov     %rcx, SP_ACK_AT(%rax)
    jmp     74f
73: orq     $SPF_ACK_NOW, SP_FLAGS(%rax)
74: mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    lea     (ST_CONFIG + QUIC_CFG_KEEP_ALIVE)(%r15), %rdx
    call    quic_idle_reset
    cmpq    $0, C_ROLE(%rbx)                /* a server: a Handshake packet validates the address and ends Initial */
    je      9f
    cmp     $SPACE_HANDSHAKE, %rbp
    jne     9f
    orq     $CF_VALIDATED, C_FLAGS(%rbx)
    INITIAL_REQUEST
    call    quic_discard_space
9:  LEAVE   SPACE_PTR_LOCALS, PK_FRAME, 2
END_FUNCTION quic_packet_in

/*
 * quic_try_open(keys, n, space) -> 0 when the packet at r12 (n bytes, the
 * packet number at r13) opens with the keys: it is copied to the packet buffer
 * of the scratch and opened there (quic_unprotect, then quic_open), the result
 * in SC_PKT_RESULT. Else the error; when quic_unprotect gave QUIC_OK, the
 * buffer then holds the packet without header protection.
 * space: the space record. rbp keys, X23 n, X24 the space record.
 */
LOCAL_FUNCTION quic_try_open
    ENTER   COPY_LOCALS
    mov     %rdi, %rbp
    mov     %rsi, X23(%rsp)
    mov     %rdx, X24(%rsp)
    lea     SC_PKT_BUF(%r14), %rdi
    mov     %r12, %rsi
    mov     X23(%rsp), %rdx
    COPY_BYTES 0
    mov     %rbp, %rdi
    lea     SC_PKT_BUF(%r14), %rsi
    mov     %r13, %rdx
    mov     X23(%rsp), %rcx
    lea     SC_PKT_WORK(%r14), %r8
    call    quic_unprotect
    test    %rax, %rax
    jnz     9f
    mov     %rbp, %rdi
    lea     SC_PKT_BUF(%r14), %rsi
    mov     %r13, %rdx
    mov     X23(%rsp), %rcx
    mov     X24(%rsp), %rax
    mov     SP_LARGEST_RECV(%rax), %r8
    lea     SC_PKT_WORK(%r14), %r9
    lea     SC_PKT_RESULT(%r14), %r10
    call    quic_open
9:  LEAVE   COPY_LOCALS
END_FUNCTION quic_try_open

/* ---------------------------------------------------------------- Frames */

.set V2_CALL_FRAME, 64
/* Adapt an unaligned frame cursor to the pair decoder's aligned inputs. */
.macro QUIC_V2_WIRE
    cmp     %rsi, %rdi
    jae     96f
    mov     %rdi, 80(%rsp)
    mov     %rsi, %r8
    sub     %rdi, %r8
    mov     $(16), %ecx
    cmp     %rcx, %r8
    cmova   %rcx, %r8
    mov     %r8, 48(%rsp)
    xor     %r9d, %r9d
97: movb    (%rdi,%r9), %al
    movb    %al, 32(%rsp,%r9)
    inc     %r9
    cmp     %r8, %r9
    jb      97b
    lea     32(%rsp), %rdi
    lea     48(%rsp), %rsi
    lea     56(%rsp), %rdx
    call    quic_v2
    test    %rax, %rax
    jnz     96f
    mov     72(%rsp), %rax
    add     80(%rsp), %rax
    jmp     98f
96: xor     %eax, %eax
98:
.endm

/*
 * quic_frames(p, n, space) -> rax 0, -1 after a CONNECTION_CLOSE, or the error
 * code; rdx bit 0 when the packet is ack-eliciting. The frames of a packet in
 * order (RFC 9000 section 19); Initial and Handshake packets carry PADDING,
 * PING, ACK, CRYPTO and CONNECTION_CLOSE only (section 12.4).
 * rbx the connection, rbp position, r12 end, r13 space, X23 ack-eliciting, X24 type.
 */
.set QFA_CALL, 32 + V2_CALL_FRAME
.set QFA_CALL_FRAME, ((QFA_SIZE + QFA_RESULT_SIZE + 15) & -16)

LOCAL_FUNCTION quic_frames
    ENTER   V2_CALL_FRAME + QFA_CALL_FRAME, 0, 2
    mov     %rdi, %rbp
    lea     (%rdi,%rsi), %r12
    mov     %rdx, %r13
    movq    $0, X23(%rsp)
    test    %rsi, %rsi
    jz      80f                             /* a packet with no frames */
1:  cmp     %r12, %rbp
    jae     90f
    mov     %rbp, %rdi
    mov     %r12, %rsi
    QUIC_VGET_WIRE (32)
    test    %rax, %rax
    jz      81f
    mov     %rax, %rbp
    mov     %rdx, X24(%rsp)
    test    %rdx, %rdx
    jz      1b                              /* PADDING */
    cmp     $SPACE_APP, %r13
    je      2f
    cmp     $0x03, %rdx
    jbe     2f
    cmp     $0x06, %rdx
    je      2f
    cmp     $0x1C, %rdx
    je      2f
    jmp     80f
2:  cmp     $0x02, %rdx
    je      20f
    cmp     $0x03, %rdx
    je      20f
    cmp     $0x1C, %rdx
    je      28f
    cmp     $0x1D, %rdx
    je      28f
    orq     $1, X23(%rsp)                   /* every other frame is ack-eliciting */
    cmp     $0x01, %rdx
    je      1b
    cmp     $0x04, %rdx
    je      21f
    cmp     $0x05, %rdx
    je      22f
    cmp     $0x06, %rdx
    je      23f
    cmp     $0x07, %rdx
    je      24f
    cmp     $0x08, %rdx
    jb      81f
    cmp     $0x0F, %rdx
    jbe     25f
    cmp     $0x10, %rdx
    je      30f
    cmp     $0x11, %rdx
    je      31f
    cmp     $0x12, %rdx
    je      32f
    cmp     $0x14, %rdx
    jbe     33f
    cmp     $0x15, %rdx
    je      34f
    cmp     $0x17, %rdx
    jbe     33f
    cmp     $0x18, %rdx
    je      25f
    cmp     $0x19, %rdx
    je      33f
    cmp     $0x1A, %rdx
    je      37f
    cmp     $0x1B, %rdx
    je      38f
    cmp     $0x1E, %rdx
    je      39f
    jmp     81f
20: lea     QFA_CALL(%rsp), %rsi            /* ACK */
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, QFA_CONN(%rsi)
    mov     %r13, QFA_SPACE(%rsi)
    mov     %rdx, QFA_TYPE(%rsi)
    lea     SC_PKT_BUF(%r14), %rdx
    mov     %rbp, %rax
    sub     %rdx, %rax
    mov     %rax, QFA_FIRST(%rsi)
    mov     %r12, %rax
    sub     %rdx, %rax
    mov     %rax, QFA_END(%rsi)
    mov     %r15, %rdi
    lea     SC_ACK_WORK(%r14), %rcx
    movq    $SC_ACK_WORK_SIZE, (%rcx)
    lea     QFA_SIZE(%rsi), %r8
    call    quic_frame_ack
    mov     (QFA_CALL + QFA_SIZE + QFA_ERROR)(%rsp), %rdx
    test    %rdx, %rdx
    jnz     98f
    mov     (QFA_CALL + QFA_SIZE + QFA_NEXT)(%rsp), %rbp
    lea     SC_PKT_BUF(%r14,%rbp), %rbp
    jmp     1b
21: lea     SC_PKT_BUF(%r14), %rdi          /* RESET_STREAM */
    lea     32(%rsp), %rsi
    sub     %rdi, %rbp
    mov     %rbp, (%rsi)
    mov     %r12, %rax
    sub     %rdi, %rax
    mov     %rax, 8(%rsi)
    lea     (SC_FRAME + 8)(%r14), %rdx
    call    quic_v3
    test    %rax, %rax
    jnz     81f
    lea     SC_FRAME(%r14), %rsi
    mov     32(%rsi), %rbp
    lea     SC_PKT_BUF(%r14,%rbp), %rbp
    inc     %eax                            /* status zero becomes the final-size flag */
    mov     %rax, 32(%rsi)
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, (%rsi)
    mov     %r15, %rdi
    lea     40(%rsi), %rdx
    call    quic_on_reset_stream
    mov     (SC_FRAME + 40)(%r14), %rax
    jmp     61f
22: mov     %rbp, %rdi                      /* STOP_SENDING */
    mov     %r12, %rsi
    QUIC_V2_WIRE
    test    %rax, %rax
    jz      81f
    mov     %rax, %rbp
    mov     %rbx, %rdi
    sub     %r15, %rdi
    mov     %rdi, 48(%rsp)
    mov     %r15, %rdi
    lea     48(%rsp), %rsi
    lea     32(%rsp), %rdx
    call    quic_on_stop_sending
    mov     32(%rsp), %rax
    jmp     61f
23: mov     %rbp, %rdi                      /* CRYPTO */
    mov     %r12, %rsi
    QUIC_V2_WIRE
    test    %rax, %rax
    jz      81f
    mov     64(%rsp), %rcx
    mov     %r12, %rdx
    sub     %rax, %rdx
    cmp     %rdx, %rcx
    ja      81f
    lea     (%rax,%rcx), %rbp
    mov     %rax, %rdx
    mov     %r13, %rdi
    mov     56(%rsp), %rsi
    lea     (%rsi,%rcx), %r8               /* RFC 9000 section 19.6 */
    shr     $62, %r8
    jnz     81f
    call    quic_on_crypto
    jmp     61f
24: cmpq    $0, C_ROLE(%rbx)                /* NEW_TOKEN: for a client, not used */
    jne     80f
    mov     %rbp, %rdi
    mov     %r12, %rsi
    QUIC_VGET_WIRE (32), 81f
    mov     %r12, %rcx
    sub     %rax, %rcx
    cmp     %rcx, %rdx
    ja      81f
    test    %rdx, %rdx
    jz      81f
    lea     (%rax,%rdx), %rbp
    jmp     1b
25: mov     %r15, %rdi                      /* STREAM or NEW_CONNECTION_ID */
    lea     32(%rsp), %rsi
    lea     SC_PKT_BUF(%r14), %rdx
    mov     %rbx, %rax
    sub     %rdi, %rax
    mov     %rax, (%rsi)
    sub     %rdx, %rbp
    mov     %rbp, 8(%rsi)
    mov     %r12, %rax
    sub     %rdx, %rax
    mov     %rax, 16(%rsi)
    mov     X24(%rsp), %rax
    mov     %rax, 24(%rsi)
    lea     32(%rsi), %rcx
    cmp     $0x18, %rax
    jne     26f
    call    quic_frame_new_cid
    jmp     27f
26: call    quic_frame_stream
27: test    %rax, %rax
    jnz     81f
    mov     64(%rsp), %rax
    mov     72(%rsp), %rbp
    lea     SC_PKT_BUF(%r14,%rbp), %rbp
    jmp     61f
30: mov     %rbp, %rdi                      /* MAX_DATA */
    mov     %r12, %rsi
    QUIC_VGET_WIRE (32), 81f
    mov     %rax, %rbp
    cmp     C_TX_MAX(%rbx), %rdx
    jbe     1b
    mov     %rdx, C_TX_MAX(%rbx)
    jmp     1b
31: mov     %rbp, %rdi                      /* MAX_STREAM_DATA */
    mov     %r12, %rsi
    QUIC_V2_WIRE
    test    %rax, %rax
    jz      81f
    mov     %rax, %rbp
    mov     %rbx, %rdi
    sub     %r15, %rdi
    mov     %rdi, 48(%rsp)
    mov     %r15, %rdi
    lea     48(%rsp), %rsi
    lea     32(%rsp), %rdx
    call    quic_on_max_stream_data
    mov     32(%rsp), %rax
    jmp     61f
32: mov     %rbp, %rdi                      /* MAX_STREAMS (bidirectional) */
    mov     %r12, %rsi
    QUIC_VGET_WIRE (32), 81f
    mov     %rax, %rbp
    movabs  $(1 << 60), %rcx
    cmp     %rcx, %rdx
    ja      81f
    cmp     C_P_STREAMS(%rbx), %rdx
    jbe     1b
    mov     %rdx, C_P_STREAMS(%rbx)
    mov     %r15, %rdi
    mov     %rbx, %rax
    sub     %rdi, %rax
    mov     %rax, 32(%rsp)
    lea     32(%rsp), %rsi
    call    quic_assign_ids
    jmp     1b
33: mov     %rbp, %rdi                      /* MAX_STREAMS (uni), DATA_BLOCKED, STREAMS_BLOCKED, RETIRE_CONNECTION_ID: one varint */
    mov     %r12, %rsi
    QUIC_VGET_WIRE (32), 81f
    mov     %rax, %rbp
    jmp     36f
34: mov     %rbp, %rdi                      /* STREAM_DATA_BLOCKED: two varints */
    mov     %r12, %rsi
    QUIC_V2_WIRE
    test    %rax, %rax
    jz      81f
    mov     %rax, %rbp
    jmp     1b
37: mov     %r12, %rax                      /* PATH_CHALLENGE */
    sub     %rbp, %rax
    cmp     $8, %rax
    jb      81f
    mov     (%rbp), %rax
    mov     %rax, C_CHALLENGE(%rbx)
    add     $8, %rbp
    orq     $CF_CHALLENGE, C_FLAGS(%rbx)
    jmp     1b
38: mov     %r12, %rax                      /* PATH_RESPONSE: we send no challenge */
    sub     %rbp, %rax
    cmp     $8, %rax
    jb      81f
    add     $8, %rbp
    jmp     1b
39: cmpq    $0, C_ROLE(%rbx)                /* HANDSHAKE_DONE: for a client */
    jne     80f
    testq   $CF_CONFIRMED, C_FLAGS(%rbx)
    jnz     1b
    CONNECTION_REQUEST X24
    call    quic_confirm
    jmp     1b
36: cmpq    $0x19, X24(%rsp)                /* Only RETIRE_CONNECTION_ID checks the sequence. */
    jne     1b
    test    %rdx, %rdx
    jnz     80f
    jmp     1b
28: lea     SC_PKT_BUF(%r14), %rdi          /* CONNECTION_CLOSE */
    lea     32(%rsp), %rsi
    mov     X24(%rsp), %rdx
    mov     64(%rsp), %rax                   /* start of the encoded type */
    lea     1(%rax), %rcx
    cmp     %rbp, %rcx
    jne     80f
    cmp     $0x1C, %rdx
    cmove   %rbp, %rax
    sub     %rdi, %rax
    mov     %rax, (%rsi)
    mov     %r12, %rax
    sub     %rdi, %rax
    mov     %rax, 8(%rsi)
    mov     %rdx, 16(%rsi)
    mov     %rbx, %rdx
    lea     ST_NOW(%r15), %rcx
    call    quic_frame_close
    test    %rax, %rax
    jnz     81f
    mov     $-1, %rax
    jmp     99f
61: test    %rax, %rax                      /* rax the error */
    jnz     99f
    jmp     1b
80: mov     $ERR_PROTOCOL, %eax
    jmp     99f
81: mov     $ERR_FRAME_ENCODING, %eax
    jmp     99f
90: xor     %eax, %eax
    jmp     99f
98: mov     %rdx, %rax
99: mov     X23(%rsp), %rdx
    LEAVE   V2_CALL_FRAME + QFA_CALL_FRAME, 0, 2
END_FUNCTION quic_frames
.space 16  /* retain downstream function placement */

/* quic_v2(wire, available, out) -> status. Publish only after both reads. */
LOCAL_FUNCTION quic_v2
    ENTER   VGET_FRAME
    mov     %rdi, %rbx
    mov     (%rsi), %rbp
    add     %rbx, %rbp                    /* one past the accessible wire extent */
    mov     %rdx, %r12
    lea     48(%rsp), %rdx
    call    quic_vget
    test    %rax, %rax
    jnz     9f
    mov     56(%rsp), %r13                /* first value */
    mov     48(%rsp), %rdi
    add     %rbx, %rdi
    mov     %rbp, %rsi
    QUIC_VGET_WIRE (32)
    test    %rax, %rax
    jz      8f
    sub     %rbx, %rax
    mov     %r13, 0(%r12)
    mov     %rdx, 8(%r12)
    mov     %rax, 16(%r12)
    xor     %eax, %eax
    jmp     9f
8:  mov     $2, %eax
9:  LEAVE   VGET_FRAME
END_FUNCTION quic_v2

/* quic_v3(packet, bounds, out) -> status. See docs/reference/packets.md#function-quic_v3. */
LOCAL_FUNCTION quic_v3
    UNWIND_END_PROLOGUE
    mov     (%rsi), %r10                   /* packet-relative cursor */
    mov     8(%rsi), %rsi                  /* exclusive end */
    mov     $3, %r11d
1:  cmp     %rsi, %r10
    jae     8f
    movzbl  (%rdi,%r10), %ecx
    mov     %ecx, %r9d
    shr     $6, %ecx
    mov     $1, %r8d
    shl     %cl, %r8
    mov     %rsi, %rax
    sub     %r10, %rax
    cmp     %r8, %rax
    jb      8f
    add     %r10, %r8
    and     $0x3f, %r9d
    inc     %r10
2:  cmp     %r8, %r10
    jae     3f
    shl     $8, %r9
    movzbl  (%rdi,%r10), %ecx
    or      %rcx, %r9
    inc     %r10
    jmp     2b
3:  mov     %r9, (%rdx)
    add     $8, %rdx
    dec     %r11
    jnz     1b
    mov     %r10, (%rdx)
    xor     %eax, %eax
    ret
8:  mov     $2, %eax
    ret
END_FUNCTION quic_v3
.space 128

/* quic_frame_ack(state, request, packet, scratch, result) -> status.
 * See docs/reference/packets.md#function-quic_frame_ack.
 */
.set QFA_OUT_SLOT, 32 + V2_CALL_FRAME + SPACE_PTR_LOCALS + QOA_SIZE
.set QFA_PACKET_SLOT, QFA_OUT_SLOT + 8
LOCAL_FUNCTION quic_frame_ack
    ENTER   V2_CALL_FRAME + SPACE_PTR_LOCALS + QOA_SIZE + 16
    mov     %rdi, %r15
    mov     %rcx, %r14
    mov     QFA_CONN(%rsi), %rbx
    add     %r15, %rbx
    mov     QFA_SPACE(%rsi), %r13
    mov     QFA_TYPE(%rsi), %rax
    mov     %rax, (SC_FRAME + 32)(%r14)
    movq    $0, (SC_FRAME + 40)(%r14)
    mov     QFA_END(%rsi), %r12
    add     %rdx, %r12
    mov     %r8, QFA_OUT_SLOT(%rsp)
    mov     %rdx, QFA_PACKET_SLOT(%rsp)
    lea     SC_ACK_RANGES(%r14), %rax
    mov     %rax, X23(%rsp)
    mov     %rdx, %rdi
    add     $QFA_FIRST, %rsi
    lea     SC_FRAME(%r14), %rdx
    call    quic_v3                         /* largest, delay, range count */
    test    %rax, %rax
    jnz     8f
    mov     QFA_PACKET_SLOT(%rsp), %rbp
    add     (SC_FRAME + 24)(%r14), %rbp
    mov     %r13, %rsi                       /* the largest: below the next packet number */
    SPACE_PTR V2_CALL_FRAME
    mov     SC_FRAME(%r14), %rcx
    cmp     SP_NEXT_PN(%rax), %rcx
    jae     7f
    mov     (SC_FRAME + 16)(%r14), %rax
    mov     %rax, X24(%rsp)
    mov     (SC_FRAME + 8)(%r14), %rax      /* the delay, in microseconds */
    mov     C_P_ACK_EXP(%rbx), %rcx
    mov     %rax, %r8
    shl     %cl, %rax
    mov     %rax, %r9
    shr     %cl, %r9
    cmp     %r8, %r9
    mov     $-1, %r9
    cmovne  %r9, %rax                       /* saturate if the shift discarded bits */
    mov     %rax, (SC_FRAME + 24)(%r14)
    mov     %rbp, %rdi                      /* the first range */
    mov     %r12, %rsi
    QUIC_VGET_WIRE (32)
    test    %rax, %rax
    jz      8f
    mov     %rax, %rbp
    mov     SC_FRAME(%r14), %rcx
    cmp     %rdx, %rcx
    jb      6f
    mov     %rcx, %r8
    sub     %rdx, %r8
    mov     %r8, X25(%rsp)
    mov     X23(%rsp), %rax
    mov     %r8, (%rax)
    mov     %rcx, 8(%rax)
    movq    $1, X26(%rsp)
1:  cmpq    $0, X24(%rsp)
    je      3f
    mov     %rbp, %rdi
    mov     %r12, %rsi
    QUIC_V2_WIRE
    test    %rax, %rax
    jz      8f
    mov     %rax, %rbp
    mov     56(%rsp), %rcx
    mov     64(%rsp), %rdx
    add     $2, %rcx
    mov     X25(%rsp), %r8
    cmp     %rcx, %r8
    jb      6f
    sub     %rcx, %r8                       /* the largest of this range */
    cmp     %rdx, %r8
    jb      6f
    mov     %r8, %r9
    sub     %rdx, %r9
    mov     %r9, X25(%rsp)
    mov     X26(%rsp), %rax
    cmp     $SC_ACK_CAP, %rax
    jae     6f
    shl     $4, %rax
    add     X23(%rsp), %rax
    mov     %r9, (%rax)
    mov     %r8, 8(%rax)
    incq    X26(%rsp)
    decq    X24(%rsp)
    jmp     1b
3:  cmpq    $0x03, (SC_FRAME + 32)(%r14)
    jne     4f
    mov     QFA_PACKET_SLOT(%rsp), %rdi     /* ECN counts */
    lea     32(%rsp), %rsi
    sub     %rdi, %rbp
    mov     %rbp, (%rsi)
    sub     %rdi, %r12
    mov     %r12, 8(%rsi)
    lea     48(%rsp), %rdx
    call    quic_v3
    test    %rax, %rax
    jnz     8f
    mov     QFA_PACKET_SLOT(%rsp), %rbp
    add     72(%rsp), %rbp
4:  lea     (32 + V2_CALL_FRAME + SPACE_PTR_LOCALS)(%rsp), %rsi
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, QOA_CONN(%rsi)
    mov     %r13, QOA_SPACE(%rsi)
    mov     X26(%rsp), %rax
    mov     %rax, QOA_COUNT(%rsi)
    mov     (SC_FRAME + 24)(%r14), %rax
    mov     %rax, QOA_DELAY(%rsi)
    mov     %r15, %rdi
    mov     X23(%rsp), %rdx
    call    quic_on_ack
    xor     %edx, %edx
    jmp     5f
6:  mov     $ERR_FRAME_ENCODING, %edx
    jmp     5f
7:  mov     $ERR_PROTOCOL, %edx
5:  mov     %rbp, %rax
    sub     QFA_PACKET_SLOT(%rsp), %rax
    jmp     9f
8:  xor     %eax, %eax
    mov     $ERR_FRAME_ENCODING, %edx
9:  mov     QFA_OUT_SLOT(%rsp), %rcx
    mov     %rax, QFA_NEXT(%rcx)
    mov     %rdx, QFA_ERROR(%rcx)
    xor     %eax, %eax
    LEAVE   V2_CALL_FRAME + SPACE_PTR_LOCALS + QOA_SIZE + 16
END_FUNCTION quic_frame_ack

/*
 * quic_frame_stream(state, request, packet, outcome) -> status.
 * Test type bits 8, 4 and 2 in turn for ID, OFF and LEN. Stage zero
 * for absent fields and check the body before entering the receiver.
 */
LOCAL_FUNCTION quic_frame_stream
    ENTER   48, 0, 2
    mov     %rdi, %rbx
    mov     %rdx, %rbp
    mov     %rcx, %r12
    mov     (%rsi), %rax
    mov     8(%rsi), %r10
    mov     24(%rsi), %r13
    mov     16(%rsi), %rsi
    mov     %rax, 32(%rsp)
    mov     %rbp, %rdi
    lea     40(%rsp), %rdx
    mov     $8, %r11d
1:  xor     %r9d, %r9d
    test    %r11, %r13
    jz      3f
    cmp     %rsi, %r10
    jae     8f
    movzbl  (%rdi,%r10), %ecx
    mov     %ecx, %r9d
    shr     $6, %ecx
    mov     $1, %r8d
    shl     %cl, %r8
    mov     %rsi, %rax
    sub     %r10, %rax
    cmp     %r8, %rax
    jb      8f
    add     %r10, %r8
    and     $0x3f, %r9d
    inc     %r10
2:  cmp     %r8, %r10
    jae     3f
    shl     $8, %r9
    movzbl  (%rdi,%r10), %ecx
    or      %rcx, %r9
    inc     %r10
    jmp     2b
3:  mov     %r9, (%rdx)
    add     $8, %rdx
    shr     $1, %r11
    cmp     $1, %r11
    jne     1b
    sub     %r10, %rsi
    mov     56(%rsp), %rax
    cmp     %rsi, %rax
    ja      8f
    test    $2, %r13b
    cmovz   %rsi, %rax
    mov     %rax, 56(%rsp)
    add     %r10, %rax
    mov     %rax, X23(%rsp)
    mov     %r10, %rax
    and     $7, %eax
    and     $1, %r13d
    mov     %rax, 64(%rsp)
    mov     %r13, 72(%rsp)
    and     $-8, %r10
    mov     %rbx, %rdi
    lea     32(%rsp), %rsi
    lea     (%rbp,%r10), %rdx
    mov     %r12, %rcx
    call    quic_on_stream_frame
    mov     X23(%rsp), %rcx
    mov     %rcx, 8(%r12)
    jmp     9f
8:  mov     $2, %eax
9:  LEAVE   48, 0, 2
END_FUNCTION quic_frame_stream
.space 272  /* retain downstream function placement */

/*
 * quic_frame_close(packet, bounds, conn, now) -> status
 * Decode error, frame type and length for transport close, or the already
 * identified type, error and length for application close. The reason must
 * fit before any connection update. The caller stops at this frame.
 */
LOCAL_FUNCTION quic_frame_close
    ENTER   0, 0, 2
    mov     %rdx, %rbx
    mov     %rcx, %rbp
    mov     %rsi, %r12
    mov     %rsp, %rdx
    call    quic_v3
    test    %rax, %rax
    jnz     9f
    mov     8(%r12), %rax
    sub     24(%rsp), %rax
    cmp     16(%rsp), %rax
    jb      8f
    movq    $QUIC_ERR_PEER, C_REASON(%rbx)
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %rsp, %rdx
    cmpq    $0x1C, 16(%r12)
    je      1f
    lea     8(%rsp), %rdx
1:  call    quic_conn_drain
    jmp     9f
8:  mov     $2, %eax
9:  LEAVE   0, 0, 2
END_FUNCTION quic_frame_close
.space 368  /* retain the placement of downstream linked functions */

/*
 * quic_frame_new_cid(state, request, packet, outcome) -> status.
 * The shared frame request supplies the connection offset and the bounded
 * packet cursor. Read the sequence number and retirement floor first.
 */
LOCAL_FUNCTION quic_frame_new_cid
    ENTER   48, 0, 2
    mov     %rdi, %rbx
    mov     %rdx, %rbp
    mov     %rcx, %r12
    mov     (%rsi), %rax
    mov     8(%rsi), %r10
    mov     16(%rsi), %rsi
    mov     %rax, 32(%rsp)
    mov     %rbp, %rdi
    lea     40(%rsp), %rdx
    mov     $16, %r11d
1:  cmp     %rsi, %r10
    jae     8f
    movzbl  (%rdi,%r10), %ecx
    mov     %ecx, %r9d
    shr     $6, %ecx
    mov     $1, %r8d
    shl     %cl, %r8
    mov     %rsi, %rax
    sub     %r10, %rax
    cmp     %r8, %rax
    jb      8f
    add     %r10, %r8
    and     $0x3f, %r9d
    inc     %r10
2:  cmp     %r8, %r10
    jae     3f
    shl     $8, %r9
    movzbl  (%rdi,%r10), %ecx
    or      %rcx, %r9
    inc     %r10
    jmp     2b
3:  mov     %r9, (%rdx)
    add     $8, %rdx
    shr     $1, %r11
    cmp     $4, %r11
    jne     1b
    /* Check both integers, the CID extent and all 16 token bytes before any write. */
    mov     40(%rsp), %r13
    mov     32(%rsp), %rdi
    add     %rdi, %rbx
    cmp     %r9, %r13
    jb      8f
    cmp     %rsi, %r10
    jae     8f
    movzbl  (%rbp,%r10), %ecx
    inc     %r10
    test    %rcx, %rcx
    jz      8f
    mov     $QUIC_CID_MAX, %rax
    cmp     %rcx, %rax
    jb      8f
    mov     %rsi, %rax
    sub     %r10, %rax
    lea     16(%rcx), %rsi
    cmp     %rsi, %rax
    jb      8f
    add     %r10, %rsi
    add     %r10, %rbp
    mov     C_RCID(%rbx), %rax
    test    %rax, %rax
    jz      70f
    mov     C_RETIRE_SEQ(%rbx), %rdx
    mov     C_RETIRE_PRIOR(%rbx), %rax
    cmp     %rax, %r9
    jae     10f
    mov     %rax, %r9
10: mov     C_RCID_SEQ(%rbx), %r8
    mov     C_NCID_SEQ(%rbx), %r11
    cmp     %r9, %r13
    jae     11f
    /* An already retired sequence still needs a retirement frame. */
    cmp     $-1, %rdx
    je      12f
    cmp     %r13, %rdx
    jne     71f
12: mov     %r13, %rdx
    jmp     60f
11: cmp     %r9, %r8
    jae     20f
    /* Only one distinct unsent retirement fits in the connection. */
    cmp     %r9, %r11
    jb      71f
    cmp     $-1, %rdx
    je      13f
    cmp     %r8, %rdx
    jne     71f
13: mov     %r8, %rdx
    mov     C_FLAGS(%rbx), %rax
    or      $CF_RESET_TOKEN, %rax
    mov     %rax, C_FLAGS(%rbx)
    lea     C_RCID(%rbx), %rdi
    cmp     $-1, %r11
    je      30f
    /* Promote the surviving spare, including its original reset token. */
    mov     (C_NCID + 0)(%rbx), %rax
    mov     %rax, 0(%rdi)
    mov     (C_NCID + 8)(%rbx), %rax
    mov     %rax, 8(%rdi)
    mov     (C_NCID + 16)(%rbx), %rax
    mov     %rax, 16(%rdi)
    mov     (C_NCID + 24)(%rbx), %rax
    mov     %rax, 24(%rdi)
    mov     (C_NCID + 32)(%rbx), %rax
    mov     %rax, 32(%rdi)
    mov     (C_NCID + 40)(%rbx), %rax
    mov     %rax, 40(%rdi)
    mov     (C_NCID + 48)(%rbx), %rax
    mov     %rax, 48(%rdi)
    cmp     %r11, %r13
    je      21f
    jmp     22f
20: cmp     %r9, %r11
    jae     23f
    cmp     $-1, %rdx
    je      14f
    cmp     %r11, %rdx
    jne     71f
14: mov     %r11, %rdx
    cmp     %r8, %r13
    jne     22f
21: mov     $NONE, %rax
    mov     %rax, C_NCID_SEQ(%rbx)
    jmp     60f
23: cmp     %r8, %r13
    je      60f
    cmp     %r11, %r13
    je      60f
    cmp     $-1, %r11
    je      22f
    jmp     71f
22: lea     C_NCID(%rbx), %rdi
30:
    /* Install one padded connection ID, sequence number and token. */
    mov     %rcx, 0(%rdi)
    movq    $0, 8(%rdi)
    movq    $0, 16(%rdi)
    movq    $0, 24(%rdi)
    mov     %r13, 32(%rdi)
    lea     8(%rdi), %rdi
    mov     $0, %r10
31: movzbl  (%rbp,%r10), %eax
    mov     %al, (%rdi,%r10)
    inc     %r10
    cmp     %rcx, %r10
    jb      31b
    add     %rcx, %rbp
    lea     32(%rdi), %rdi
    mov     $0, %r10
    mov     $16, %rcx
32: movzbl  (%rbp,%r10), %eax
    mov     %al, (%rdi,%r10)
    inc     %r10
    cmp     %rcx, %r10
    jb      32b
60: mov     %r9, C_RETIRE_PRIOR(%rbx)
    mov     %rdx, C_RETIRE_SEQ(%rbx)
    mov     $0, %rax
    jmp     72f
70: mov     $ERR_PROTOCOL, %rax
    jmp     72f
71: mov     $ERR_CID_LIMIT, %rax
72: mov     %rax, 0(%r12)
    mov     %rsi, 8(%r12)
    mov     $0, %rax
    jmp     9f
8:  mov     $2, %rax
9:  LEAVE   48, 0, 2
END_FUNCTION quic_frame_new_cid

/*
 * quic_on_crypto(space, offset, data, len) -> 0 or the error code: CRYPTO
 * data joins the receive block of the space (at most 4 separate ranges, the
 * block CRYPTO_ROOM bytes), then TLS takes the messages that are complete.
 * rbx the connection, rbp the space record, r12 offset, r13 data, X23 len,
 * X24 the block, X25 space, X26 end.
 */
LOCAL_FUNCTION quic_on_crypto
    ENTER   SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS
    mov     %rdi, X25(%rsp)
    mov     %rsi, %r12
    mov     %rdx, %r13
    mov     %rcx, X23(%rsp)
    mov     X25(%rsp), %rsi
    SPACE_PTR 0
    mov     %rax, %rbp
    mov     SP_CRX(%rbp), %rax
    test    %rax, %rax
    jnz     1f
    mov     $CRYPTO_ROOM, %edi
    HEAP_ALLOC SPACE_PTR_LOCALS + COPY_LOCALS
    test    %rax, %rax
    jz      7f
    mov     %rax, SP_CRX(%rbp)
    movq    $0, SP_CRX_BASE(%rbp)
    movq    $0, SP_CRX_DONE(%rbp)
    movq    $0, SP_CRX_NR(%rbp)
1:  mov     %rax, X24(%rsp)
    mov     SP_CRX_BASE(%rbp), %rax
    mov     %r12, %rcx
    add     X23(%rsp), %rcx
    cmp     %rcx, %rax
    jae     8f                              /* taken already */
    cmp     %rax, %r12
    jae     2f
    mov     %rax, %rcx
    sub     %r12, %rcx
    add     %rcx, %r13
    sub     %rcx, X23(%rsp)
    mov     %rax, %r12
2:  sub     %rax, %r12                      /* block offsets */
    mov     X23(%rsp), %rcx
    lea     (%r12,%rcx), %rdx
    mov     %rdx, X26(%rsp)
    cmp     $CRYPTO_ROOM, %rdx
    ja      6f
    test    %rcx, %rcx
    jz      8f
    movzbl  SP_CRX_NR(%rbp), %eax           /* a fifth separate range does not fit */
    cmp     $4, %eax
    jb      3f
    /* Borrow SPACE_PTR's dead locals and the first COPY_BYTES word. */
    lea     SP_CRX_NR(%rbp), %rdi
    mov     %r12, 32(%rsp)
    mov     %rdx, 40(%rsp)
    lea     32(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    quic_crx_touches
    cmpq    $0, 48(%rsp)
    jz      6f
3:  mov     X24(%rsp), %rdi
    add     %r15, %rdi
    add     %r12, %rdi
    mov     %r13, %rsi
    mov     X23(%rsp), %rdx
    COPY_BYTES SPACE_PTR_LOCALS
    lea     SP_CRX_NR(%rbp), %rdi
    mov     %r12, 32(%rsp)
    mov     X26(%rsp), %rdx
    mov     %rdx, 40(%rsp)
    movq    $4, 48(%rsp)
    lea     32(%rsp), %rsi
    call    quic_ranges_add
    mov     X25(%rsp), %rdi
    call    quic_tls_feed
    jmp     9f
6:  mov     $ERR_CRYPTO_BUFFER, %eax
    jmp     9f
7:  mov     $ERR_INTERNAL, %eax
    jmp     9f
8:  xor     %eax, %eax
9:  LEAVE   SPACE_PTR_LOCALS + COPY_LOCALS + HEAP_ALLOC_LOCALS
END_FUNCTION quic_on_crypto

/* quic_crx_touches(received, query, touches) -> status. A leaf. */
LOCAL_FUNCTION quic_crx_touches
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rcx
    mov     (%rsi), %r8
    mov     8(%rsi), %r9
    lea     8(%rdi), %rdi
    xor     %eax, %eax
1:  test    %rcx, %rcx
    jz      8f
    lea     16(%rdi), %rdi
    dec     %rcx
    cmp     -16(%rdi), %r9
    jb      1b
    cmp     -8(%rdi), %r8
    ja      1b
    inc     %eax
8:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_crx_touches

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
    mov     %rdi, %r15
    mov     (%rsi), %rbp
    mov     %rdx, %r12
    mov     ST_CONN_OFF(%r15), %rbx
    add     %r15, %rbx
    mov     %rbx, %rdi
    lea     ST_CONN_COUNT(%r15), %rsi
    movq    $C_SIZE, 32(%rsp)
    lea     32(%rsp), %rdx
    lea     40(%rsp), %rcx
    call    quic_alloc_slot
    test    %eax, %eax
    jz      10f
    xor     %eax, %eax
    jmp     9f
10: add     40(%rsp), %rbx
    movq    $CS_HANDSHAKE, C_STATE(%rbx)
    mov     %rbp, C_ROLE(%rbx)
    mov     $NONE, %rax
    mov     %rax, C_NCID_SEQ(%rbx)
    mov     %rax, C_RETIRE_SEQ(%rbx)
    mov     %rax, (C_RSCID + QUIC_CID_LENGTH)(%rbx)
    mov     %rax, C_PHASE_PN(%rbx)
    mov     %rax, C_PREV_UNTIL(%rbx)
    mov     %rax, C_STREAM_HEAD(%rbx)
    mov     %rax, C_RTT_FIRST(%rbx)
    mov     %rax, C_LOSS_AT(%rbx)
    mov     %rax, C_IDLE_AT(%rbx)
    mov     %rax, C_CLOSE_AT(%rbx)
    mov     %rax, C_PING_AT(%rbx)
    mov     %rax, C_SSTHRESH(%rbx)
    lea     C_SPACES(%rbx), %rcx
    mov     $3, %edx
1:  mov     %rax, SP_LARGEST_ACKED(%rcx)
    mov     %rax, SP_LARGEST_RECV(%rcx)
    mov     %rax, SP_ACK_AT(%rcx)
    mov     %rax, SP_LOSS_TIME(%rcx)
    mov     %rax, SP_LAST_ELICIT(%rcx)
    add     $SP_SIZE, %rcx
    dec     %edx
    jnz     1b
    movq    $INITIAL_WINDOW, C_CWND(%rbx)
    movq    $INITIAL_RTT, C_RTT_SMOOTH(%rbx)
    movq    $(INITIAL_RTT / 2), C_RTT_VAR(%rbx)
    movq    $25000, C_P_ACK_DELAY(%rbx)
    movq    $3, C_P_ACK_EXP(%rbx)
    mov     ST_NOW(%r15), %rax
    mov     %rax, C_START(%rbx)
    CFG     %rax, QUIC_CFG_MAX_DATA
    mov     %rax, C_RX_MAX(%rbx)
    CFG     %rax, QUIC_CFG_MAX_STREAMS
    mov     %rax, C_PEER_MAX(%rbx)
    CFG     %rax, QUIC_CFG_IDLE
    imul    $1000, %rax, %rax
    mov     %rax, C_IDLE_US(%rbx)
    /* Our connection ID. */
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    lea     ST_CONN_OFF(%r15), %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    quic_conn_index
    mov     40(%rsp), %rax
    movw    %ax, C_LCID(%rbx)
    movl    C_GEN(%rbx), %eax
    movw    %ax, (C_LCID + 2)(%rbx)
    lea     (C_LCID + 4)(%rbx), %rdi
    mov     $4, %esi
    call    quic_random
    /* The ring of sent packets. */
    CFG     %rax, QUIC_CFG_SENT
    imul    $SR_SIZE, %rax, %rdi
    HEAP_ALLOC ZERO_LOCALS
    test    %rax, %rax
    jz      8f
    mov     %rax, C_SENT(%rbx)
    lea     (HB_ORDER - HB_HEADER)(%r15,%rax), %rdi
    lea     C_SENT_CAP(%rbx), %rsi
    call    quic_heap_room
    mov     C_SENT_CAP(%rbx), %rax
    shr     $7, %rax                        /* SR_SIZE is 128 */
    mov     %rax, C_SENT_CAP(%rbx)
    /* Initialize the history descriptor in the sent ring's spare tail. */
    shl     $7, %rax
    add     C_SENT(%rbx), %rax
    add     %r15, %rax
    movq    $0, QPH_OFFSET(%rax)
    movq    $0, QPH_CAP(%rax)
    movq    $0, QPH_COUNT(%rax)
    /* The TLS block. */
    mov     $T_SIZE, %edi
    HEAP_ALLOC ZERO_LOCALS
    test    %rax, %rax
    jz      8f
    mov     %rax, C_TLS(%rbx)
    lea     (%r15,%rax), %rbp
    mov     %rbp, %rdi
    mov     $T_LIST, %esi
    ZERO_BYTES 0
    movq    $(QUIC_BL_FIXED + TRANSCRIPT_ROOM), (T_LIST + QUIC_BL_SIZE)(%rbp)
    movq    $QUIC_BL_FIXED, (T_LIST + QUIC_BL_OFFSET)(%rbp)
    movq    $0, (T_LIST + QUIC_BL_COUNT)(%rbp)
    mov     %rbx, %rax
    sub     %r15, %rax
    jmp     9f
8:  mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    quic_conn_free
    xor     %eax, %eax
9:  mov     %rax, (%r12)
    xor     %eax, %eax
    LEAVE   ZERO_LOCALS + HEAP_ALLOC_LOCALS
END_FUNCTION quic_conn_new

/*
 * quic_conn_free(state, offset): release the connection's heap blocks and
 * streams, then mark its slot free. The input word is state-relative.
 */
LOCAL_FUNCTION quic_conn_free
    ENTER   STREAM_PTR_LOCALS + HEAP_FREE_LOCALS
    mov     %rdi, %r15
    mov     (%rsi), %rbx
    add     %r15, %rbx
    mov     C_TLS(%rbx), %rdi
    HEAP_FREE STREAM_PTR_LOCALS
    mov     C_SENT(%rbx), %r13
    test    %r13, %r13
    jz      4f
    mov     C_SENT_CAP(%rbx), %rax
    shl     $7, %rax                       /* SR_SIZE is 128 */
    add     %r13, %rax
    mov     QPH_OFFSET(%r15,%rax), %rdi
    test    %rdi, %rdi
    jz      5f
    HEAP_FREE STREAM_PTR_LOCALS
5:  mov     %r13, %rdi
    HEAP_FREE STREAM_PTR_LOCALS
4:  mov     C_TOKEN(%rbx), %rdi
    HEAP_FREE STREAM_PTR_LOCALS
    lea     C_SPACES(%rbx), %rbp
    mov     $3, %r12d
1:  mov     SP_CTX(%rbp), %rdi
    HEAP_FREE STREAM_PTR_LOCALS
    mov     SP_CRX(%rbp), %rdi
    HEAP_FREE STREAM_PTR_LOCALS
    movq    $0, SP_CTX(%rbp)
    movq    $0, SP_CRX(%rbp)
    add     $SP_SIZE, %rbp
    dec     %r12
    jnz     1b
    mov     C_STREAM_HEAD(%rbx), %r12       /* every stream of the connection */
2:  cmp     $-1, %r12
    je      3f
    STREAM_PTR 0, 0, %r12
    mov     S_NEXT(%rax), %r12             /* save the successor before unlink */
    lea     40(%rsp), %rsi
    mov     %r15, %rdi
    call    quic_stream_free
    jmp     2b
3:  xor     %eax, %eax
    mov     %rax, C_TLS(%rbx)
    mov     %rax, C_SENT(%rbx)
    mov     %rax, C_TOKEN(%rbx)
    mov     %eax, C_USED(%rbx)
    LEAVE   STREAM_PTR_LOCALS + HEAP_FREE_LOCALS
END_FUNCTION quic_conn_free

/* quic_space(space, offset): produce the connection-relative byte offset. */
LOCAL_FUNCTION quic_space
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    imul    $SP_SIZE, %rax, %rax
    add     $C_SPACES, %rax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION quic_space

/*
 * quic_conn_find(dcid, n, node, offset) -> status.
 * dcid is an aligned eight-byte input, read only when *n is eight.
 * The result is the node-relative slot offset, or zero on a miss.
 */
LOCAL_FUNCTION quic_conn_find
    UNWIND_END_PROLOGUE
    cmpq    $8, (%rsi)
    jne     8f
    mov     (%rdi), %r8
    movzwl  %r8w, %eax
    cmp     ST_CONN_COUNT(%rdx), %rax
    jae     8f
    imul    $C_SIZE, %rax, %rax
    add     ST_CONN_OFF(%rdx), %rax
    lea     (%rdx,%rax), %r9
    cmpl    $0, C_USED(%r9)
    je      8f
    cmp     C_LCID(%r9), %r8
    jne     8f
    cmpq    $CS_DONE, C_STATE(%r9)
    je      8f
    jmp     9f
8:  xor     %eax, %eax
9:  mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_conn_find

/* Lookup by original destination ID, socket and address. Output is a
 * node-relative slot offset or zero. All arguments are buffer pointers. */
LOCAL_FUNCTION quic_conn_find_odcid
    UNWIND_END_PROLOGUE
    cmpq    $QUIC_CID_SIZE, (%r8)
    jb      7f
    mov     QUIC_CID_LENGTH(%rdi), %rax
    cmp     $QUIC_CID_MAX, %rax
    ja      8f
    mov     ST_CONN_COUNT(%rcx), %r8
    mov     ST_CONN_OFF(%rcx), %r10
    add     %rcx, %r10
    mov     (%rsi), %rsi
1:  test    %r8, %r8
    jz      8f
    cmpl    $0, C_USED(%r10)
    je      2f
    cmpq    $0, C_ROLE(%r10)
    je      2f
    cmpq    $CS_HANDSHAKE, C_STATE(%r10)
    jne     2f
    cmp     %rsi, C_SOCKET(%r10)
    jne     2f
    cmp     %rax, (C_ODCID + QUIC_CID_LENGTH)(%r10)
    jne     2f
    mov     QUIC_CID_ID(%rdi), %r11
    cmp     %r11, (C_ODCID + QUIC_CID_ID)(%r10)
    jne     2f
    mov     (QUIC_CID_ID + 8)(%rdi), %r11
    cmp     %r11, (C_ODCID + QUIC_CID_ID + 8)(%r10)
    jne     2f
    mov     (QUIC_CID_ID + 16)(%rdi), %r11
    cmp     %r11, (C_ODCID + QUIC_CID_ID + 16)(%r10)
    jne     2f
    mov     0(%rdx), %r11
    cmp     %r11, C_ADDR(%r10)
    jne     2f
    mov     8(%rdx), %r11
    cmp     %r11, (C_ADDR + 8)(%r10)
    jne     2f
    mov     16(%rdx), %r11
    cmp     %r11, (C_ADDR + 16)(%r10)
    jne     2f
    mov     24(%rdx), %r11
    cmp     %r11, (C_ADDR + 24)(%r10)
    jne     2f
    sub     %rcx, %r10
    jmp     9f
2:  add     $C_SIZE, %r10
    dec     %r8
    jmp     1b
7:  mov     $1, %eax
    ret
8:  xor     %r10d, %r10d
9:  mov     %r10, (%r9)
    xor     %eax, %eax
    ret
END_FUNCTION quic_conn_find_odcid

/* RFC 9002 §6.2.1. Arguments: connection slot, space word, period output word. */
LOCAL_FUNCTION quic_pto_period
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    cmp     $SPACE_APP, %rsi
    ja      9f
    mov     C_RTT_VAR(%rdi), %rax
    mov     %rax, %r8
    shr     $62, %r8
    jnz     9f
    shl     $2, %rax
    mov     $1000, %r8d
    cmp     %r8, %rax
    cmovb   %r8, %rax
    add     C_RTT_SMOOTH(%rdi), %rax
    jc      9f
    cmp     $SPACE_APP, %rsi
    jne     1f
    add     C_P_ACK_DELAY(%rdi), %rax
    jc      9f
1:  mov     C_PTO_COUNT(%rdi), %rcx
    cmp     $64, %rcx
    jae     9f
    mov     %rax, %r8
    shl     %cl, %rax
    mov     %rax, %r9
    shr     %cl, %r9
    cmp     %r8, %r9
    jne     9f
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
9:  mov     $QUIC_INVALID_ARGUMENT, %eax
    ret
END_FUNCTION quic_pto_period

/*
 * quic_conn_close(conn, now, error, reason) -> status: queue a local
 * CONNECTION_CLOSE and stay closing for three probe timeouts.
 */
LOCAL_FUNCTION quic_conn_close
    UNWIND_END_PROLOGUE
    cmpq    $CS_CLOSING, C_STATE(%rdi)
    jae     9f
    mov     (%rdx), %rax
    mov     %rax, C_ERROR(%rdi)
    cmpq    $0, C_REASON(%rdi)
    jne     1f
    mov     (%rcx), %rax
    mov     %rax, C_REASON(%rdi)
1:  movq    $CS_CLOSING, C_STATE(%rdi)
    mov     C_FLAGS(%rdi), %rax
    or      $(CF_CLOSE_FRAME | CF_GONE), %rax
    mov     %rax, C_FLAGS(%rdi)
    jmp     quic_close_timer
9:  xor     %eax, %eax
    ret
END_FUNCTION quic_conn_close

/* Preserve the verified drain and close-timer layout. */
.space 30

/*
 * quic_conn_drain(conn, now, error) -> status: the peer closed, or a stateless reset came: the
 * connection drains for three probe timeouts and sends nothing (RFC 9000
 * section 10.2.2).
 */
LOCAL_FUNCTION quic_conn_drain
    UNWIND_END_PROLOGUE
    mov     C_STATE(%rdi), %rax
    cmp     $CS_DRAINING, %rax
    jae     9f
    cmp     $CS_CLOSING, %rax
    je      1f
    mov     (%rdx), %rax
    mov     %rax, C_ERROR(%rdi)
1:  movq    $CS_DRAINING, C_STATE(%rdi)
    mov     C_FLAGS(%rdi), %rax
    or      $CF_GONE, %rax
    and     $~CF_CLOSE_FRAME, %rax
    mov     %rax, C_FLAGS(%rdi)
    jmp     quic_close_timer
9:  xor     %eax, %eax
    ret
END_FUNCTION quic_conn_drain

/* Keep the checked timer's PC-relative call to quic_pto_period unchanged. */
.space 32

/* Install a three-PTO deadline from an explicit clock snapshot. */
LOCAL_FUNCTION quic_close_timer
    sub     $40, %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    movq    $SPACE_APP, 16(%rsp)
    movq    $0, C_PTO_COUNT(%rdi)
    lea     16(%rsp), %rsi
    lea     24(%rsp), %rdx
    call    quic_pto_period
    test    %rax, %rax
    jnz     1f
    mov     24(%rsp), %rax
    mov     8(%rsp), %rcx
    mov     (%rcx), %r8
    add     %rax, %r8
    jc      1f
    add     %rax, %r8
    jc      1f
    add     %rax, %r8
    jc      1f
    cmp     $NONE, %r8
    jne     2f
1:  mov     $(NONE - 1), %r8
2:  mov     0(%rsp), %rdi
    mov     %r8, C_CLOSE_AT(%rdi)
    movq    $NONE, C_LOSS_AT(%rdi)
    movq    $NONE, C_PING_AT(%rdi)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $40, %rsp
    UNWIND_FREE 40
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
    mov     %rdi, %r15
    mov     QDS_CONN(%rsi), %rbx
    add     %r15, %rbx
    mov     %rsi, %rbp
    lea     QDS_SPACE(%rbp), %rdi
    lea     32(%rsp), %rsi
    call    quic_space
    mov     32(%rsp), %r12
    add     %rbx, %r12
    testq   $SPF_DISCARDED, SP_FLAGS(%r12)
    jnz     9f
    movq    $SPF_DISCARDED, SP_FLAGS(%r12)
    mov     %r15, %rdi
    mov     %rbp, %rsi
    call    quic_drop_space_records
    mov     SP_CTX(%r12), %rdi
    HEAP_FREE 0
    mov     SP_CRX(%r12), %rdi
    HEAP_FREE 0
    movq    $0, SP_CTX(%r12)
    movq    $0, SP_CRX(%r12)
    movq    $0, SP_CTX_LEN(%r12)
    movq    $0, SP_CTX_SENT(%r12)
    movq    $0, SP_ACK_COUNT(%r12)
    movq    $NONE, SP_ACK_AT(%r12)
    movq    $NONE, SP_LOSS_TIME(%r12)
    movq    $NONE, SP_LAST_ELICIT(%r12)
    movq    $0, C_PTO_COUNT(%rbx)
    mov     %rbx, %rdi
    lea     ST_NOW(%r15), %rsi
    call    quic_set_loss_timer
9:  LEAVE   HEAP_FREE_LOCALS
END_FUNCTION quic_discard_space

/*
 * quic_confirm(state, connection) -> status. Confirm a client handshake,
 * discard the Handshake space and release the TLS block.
 */
LOCAL_FUNCTION quic_confirm
    ENTER   HEAP_FREE_LOCALS, 0, 1
    mov     %rdi, %rbp
    mov     (%rsi), %rbx
    add     %rbp, %rbx
    orq     $CF_CONFIRMED, C_FLAGS(%rbx)
    mov     (%rsi), %rax
    mov     %rax, X23(%rsp)
    movq    $SPACE_HANDSHAKE, X24(%rsp)
    mov     %rsp, %rsi
    call    quic_discard_space
    mov     C_TLS(%rbx), %rdi
    mov     %rdi, 32(%rsp)
    lea     32(%rsp), %rsi
    mov     %rbp, %rdi
    call    quic_heap_free
    movq    $0, C_TLS(%rbx)
    xor     %eax, %eax
    LEAVE   HEAP_FREE_LOCALS, 0, 1
END_FUNCTION quic_confirm

/*
 * Restart from the explicit connection, clock word and keep-alive word.
 * UINT64_MAX / 1000 bounds the millisecond values before conversion.
 */
LOCAL_FUNCTION quic_idle_reset
    sub     $56, %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     C_IDLE_US(%rdi), %rcx
    mov     C_P_IDLE(%rdi), %rax
    movabs  $0x4189374bc6a7ef, %r8
    cmp     %r8, %rax
    ja      1f
    imul    $1000, %rax, %rax
    jmp     2f
1:  mov     $NONE, %rax
2:  test    %rcx, %rcx
    jz      3f
    test    %rax, %rax
    cmovz   %rcx, %rax
    cmp     %rcx, %rax
    cmova   %rcx, %rax
3:  test    %rax, %rax
    jz      5f
    mov     %rax, 24(%rsp)
    movq    $SPACE_APP, 32(%rsp)
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    quic_pto_period
    test    %rax, %rax
    jnz     4f
    mov     40(%rsp), %rax
    mov     %rax, %r8
    add     %r8, %rax
    jc      4f
    add     %r8, %rax
    jc      4f
    mov     24(%rsp), %rcx
    cmp     %rcx, %rax
    cmovb   %rcx, %rax
    mov     8(%rsp), %rsi
    add     (%rsi), %rax
    jc      4f
    cmp     $NONE, %rax
    jne     6f
4:  mov     $(NONE - 1), %rax
    jmp     6f
5:  mov     $NONE, %rax
6:  mov     0(%rsp), %rdi
    mov     %rax, C_IDLE_AT(%rdi)
    mov     16(%rsp), %rdx
    mov     (%rdx), %rax
    test    %rax, %rax
    jz      8f
    movabs  $0x4189374bc6a7ef, %r8
    cmp     %r8, %rax
    ja      7f
    imul    $1000, %rax, %rax
    mov     8(%rsp), %rsi
    add     (%rsi), %rax
    jc      7f
    cmp     $NONE, %rax
    jne     9f
7:  mov     $(NONE - 1), %rax
    jmp     9f
8:  mov     $NONE, %rax
9:  mov     %rax, C_PING_AT(%rdi)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $56, %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_idle_reset

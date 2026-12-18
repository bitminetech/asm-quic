/*
 * Bidirectional streams (RFC 9000 sections 2, 3 and 4): slots, the send queue
 * with its acknowledged and lost ranges, the receive segments, flow control,
 * and what the application hears. rbx the connection, where a function uses it.
 */

.set ERR_FLOW_CONTROL, 0x03
.set ERR_STREAM_LIMIT, 0x04
.set ERR_STREAM_STATE, 0x05
.set ERR_FINAL_SIZE, 0x06

/* ---------------------------------------------------------------- Slots */

/*
 * quic_stream_new(state, request) -> status. Link the first free stream
 * to the connection in QSN_CONN. A pending local ID is NONE.
 */
LOCAL_FUNCTION quic_stream_new
    ENTER   CONN_PTR_LOCALS
    mov     %rdi, %r15
    mov     %rsi, %rbp
    mov     QSN_CONN(%rsi), %rbx
    add     ST_STREAM_OFF(%r15), %rdi
    mov     %rdi, %r13
    lea     ST_STREAM_COUNT(%r15), %rsi
    movq    $S_SIZE, 32(%rsp)
    lea     32(%rsp), %rdx
    lea     40(%rsp), %rcx
    call    quic_alloc_slot
    test    %eax, %eax
    jnz     9f
    add     %r15, %rbx
    add     40(%rsp), %r13
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    lea     ST_CONN_OFF(%r15), %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    quic_conn_index
    mov     40(%rsp), %rax
    mov     %rax, S_CONN(%r13)
    movl    C_GEN(%rbx), %eax
    mov     %rax, S_CONN_GEN(%r13)
    mov     QSN_ID(%rbp), %rdx
    mov     %rdx, S_ID(%r13)
    mov     QSN_TAG(%rbp), %rax
    mov     %rax, S_TAG(%r13)
    xor     %eax, %eax
    cmp     $NONE, %rdx
    sete    %al                            /* local opens wait for assignment */
    mov     C_P_SD_LOCAL(%rbx,%rax,8), %rcx
    mov     %rcx, S_TX_MAX(%r13)
    or      $SF_TELL_OPEN, %eax
    mov     %rax, S_FLAGS(%r13)
    movq    $NONE, S_RX_FINAL(%r13)
    CFG     %rax, QUIC_CFG_STREAM_DATA
    mov     %rax, S_RX_MAX(%r13)
    mov     C_STREAM_HEAD(%rbx), %rax
    mov     %rax, S_NEXT(%r13)
    mov     %r13, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    lea     ST_STREAM_OFF(%r15), %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    quic_stream_index
    mov     40(%rsp), %rax
    mov     %rax, C_STREAM_HEAD(%rbx)
    xor     %eax, %eax
9:  LEAVE   CONN_PTR_LOCALS
END_FUNCTION quic_stream_new

/*
 * quic_stream_free(state, offset): its chunks and segments go, it leaves the list of
 * its connection, and the slot is free. rbp stream, r12 its connection, r13 its index.
 */
LOCAL_FUNCTION quic_stream_free
    ENTER   STREAM_PTR_LOCALS + HEAP_FREE_LOCALS
    mov     %rdi, %r15
    mov     (%rsi), %rax
    lea     (%r15,%rax), %rbp
    mov     %rbp, %rsi
    add     $S_CONN, %rsi                   /* borrow the slot's index word */
    lea     ST_CONN_OFF(%r15), %rdi
    lea     40(%rsp), %rdx
    call    quic_conn_at
    mov     40(%rsp), %rax
    lea     (%r15,%rax), %rax
    mov     %rax, %r12
1:  mov     S_Q_HEAD(%rbp), %rdi
    test    %rdi, %rdi
    jz      2f
    mov     Q_NEXT(%r15,%rdi), %rax
    mov     %rax, S_Q_HEAD(%rbp)
    HEAP_FREE STREAM_PTR_LOCALS
    jmp     1b
2:  mov     S_RX_HEAD(%rbp), %rdi
    test    %rdi, %rdi
    jz      3f
    mov     R_NEXT(%r15,%rdi), %rax
    mov     %rax, S_RX_HEAD(%rbp)
    HEAP_FREE STREAM_PTR_LOCALS
    jmp     2b
3:  /* Unlink using the stream table index. */
    mov     %rbp, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    lea     ST_STREAM_OFF(%r15), %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    quic_stream_index
    mov     40(%rsp), %r13
    mov     C_STREAM_HEAD(%r12), %rax
    cmp     %r13, %rax
    jne     4f
    mov     S_NEXT(%rbp), %rcx
    mov     %rcx, C_STREAM_HEAD(%r12)
    jmp     6f
4:  cmp     $-1, %rax
    je      6f
    mov     %rax, %rdi
    STREAM_PTR
    mov     S_NEXT(%rax), %rcx
    cmp     %r13, %rcx
    je      5f
    mov     %rcx, %rax
    jmp     4b
5:  mov     S_NEXT(%rbp), %rcx
    mov     %rcx, S_NEXT(%rax)
6:  movl    $0, S_USED(%rbp)
    xor     %eax, %eax
    LEAVE   STREAM_PTR_LOCALS + HEAP_FREE_LOCALS
END_FUNCTION quic_stream_free

/* quic_stream_find(state, head, id, offset): see docs/reference/streams.md. */
LOCAL_FUNCTION quic_stream_find
    UNWIND_END_PROLOGUE
    mov     ST_STREAM_OFF(%rdi), %r8
    mov     (%rsi), %rax
    mov     (%rdx), %rdx
1:  cmp     $NONE, %rax
    je      2f
    imul    $S_SIZE, %rax, %rax
    add     %r8, %rax
    lea     (%rdi,%rax), %r9
    cmp     %rdx, S_ID(%r9)
    je      2f
    mov     S_NEXT(%r9), %rax
    jmp     1b
2:  mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_stream_find

/* quic_assign_ids(state, connection_offset): see docs/reference/streams.md. */
LOCAL_FUNCTION quic_assign_ids
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    add     %rdi, %rsi
    add     ST_STREAM_OFF(%rdi), %rdi
    mov     C_LOCAL_OPEN(%rsi), %rcx
1:  cmp     C_P_STREAMS(%rsi), %rcx
    jae     4f
    mov     C_STREAM_HEAD(%rsi), %rdx
    xor     %r8d, %r8d
2:  cmp     $NONE, %rdx
    je      3f
    imul    $S_SIZE, %rdx, %r10
    add     %rdi, %r10
    cmpq    $NONE, S_ID(%r10)
    jne     5f
    mov     %r10, %r8
5:  mov     S_NEXT(%r10), %rdx
    jmp     2b
3:  test    %r8, %r8
    jz      4f
    lea     (,%rcx,4), %r9
    or      C_ROLE(%rsi), %r9
    mov     %r9, S_ID(%r8)
    inc     %rcx
    mov     %rcx, C_LOCAL_OPEN(%rsi)
    jmp     1b
4:  xor     %eax, %eax
    ret
END_FUNCTION quic_assign_ids

/* ---------------------------------------------------------------- Events of the application */

/*
 * quic_on_open_stream(event, state, actions) -> status: a new stream of ours on the connection; its ID
 * comes when MAX_STREAMS allows. STREAM_OPENED tells the application its
 * handle; a handle 0 means no slot was free or the connection is gone.
 * X23 the event.
 */
LOCAL_FUNCTION quic_on_open_stream
    ENTER   32, 0, 1
    mov     %rdi, X23(%rsp)
    mov     %rsi, %rbx
    mov     %rdx, %rbp
    lea     QUIC_EV_CONN(%rdi), %rsi
    mov     %rbx, %rdi
    lea     X24(%rsp), %rdx
    call    quic_conn
    mov     X24(%rsp), %rax
    test    %rax, %rax
    jz      7f
    cmpq    $CS_ACTIVE, C_STATE(%rbx,%rax)
    jne     7f
    mov     $NONE, %rax
    mov     %rax, X25(%rsp)
    mov     X23(%rsp), %rcx
    mov     QUIC_EV_OPEN_TAG(%rcx), %rcx
    mov     %rcx, X26(%rsp)
    mov     %rbx, %rdi
    lea     X24(%rsp), %rsi
    call    quic_stream_new
    test    %eax, %eax
    jnz     7f
    mov     %rbx, %rdi
    lea     X24(%rsp), %rsi
    call    quic_assign_ids
    jmp     9f
7:  mov     $QUIC_ACTION_STREAM_OPENED, %edi /* no stream: handle 0 */
    mov     $QUIC_ACT_OPENED_SIZE, %esi
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    mov     %rbp, %rdi
    lea     32(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    quic_action
    test    %rax, %rax
    jnz     9f
    mov     48(%rsp), %rax
    add     %rbp, %rax
    mov     X23(%rsp), %rcx
    mov     QUIC_EV_CONN(%rcx), %rdx
    mov     %rdx, QUIC_ACT_S_CONN(%rax)
    mov     QUIC_EV_OPEN_TAG(%rcx), %rdx
    mov     %rdx, QUIC_ACT_S_TAG(%rax)
    xor     %eax, %eax
9:  LEAVE   32, 0, 1
END_FUNCTION quic_on_open_stream

/*
 * quic_on_stream_write(event, state) -> status. The event and state are
 * disjoint. A successful call ignores an ineligible stream, queues the
 * data or resets the stream with code zero on exhaustion. Check the QUIC
 * offset limit before adding the byte count. Both copy spans are aligned.
 */
LOCAL_FUNCTION quic_on_stream_write
    ENTER   0, 0, 2
    mov     %rsi, %r13
    mov     %rdi, X23(%rsp)
    lea     QUIC_EV_STREAM(%rdi), %rsi
    mov     %r13, %rdi
    lea     X24(%rsp), %rdx
    call    quic_stream
    mov     X24(%rsp), %rax
    test    %rax, %rax
    jz      9f
    lea     (%r13,%rax), %rbp
    testq   $(SF_FIN_WANT | SF_RESET), S_FLAGS(%rbp)
    jnz     9f
    mov     X23(%rsp), %rcx
    mov     QUIC_EV_WRITE_COUNT(%rcx), %rax
    mov     %rax, %rbx
    test    %rax, %rax
    jz      9f
    mov     S_WRITTEN(%rbp), %rcx
    movabs  $0x3fffffffffffffff, %rdx
    sub     %rcx, %rdx
    cmp     %rdx, %rax
    ja      8f
    sub     S_Q_BASE(%rbp), %rcx
    add     %rax, %rcx
    mov     (ST_CONFIG + QUIC_CFG_STREAM_QUEUE)(%r13), %rdx
    cmp     %rdx, %rcx
    ja      8f
    lea     Q_DATA(%rax), %rdi
    mov     %rdi, X25(%rsp)
    mov     %r13, %rdi
    lea     X25(%rsp), %rsi
    lea     X26(%rsp), %rdx
    call    quic_heap_alloc
    mov     X26(%rsp), %rax
    test    %rax, %rax
    jz      8f
    mov     %rax, %r12
    lea     (%r13,%r12), %rax
    movq    $0, Q_NEXT(%rax)
    mov     %rbx, Q_LEN(%rax)
    lea     Q_DATA(%rax), %rdi
    mov     X23(%rsp), %rsi
    add     $QUIC_EV_WRITE_DATA, %rsi
    mov     %rbx, X25(%rsp)
    lea     X25(%rsp), %rdx
    call    quic_copy
    mov     S_Q_TAIL(%rbp), %rax
    test    %rax, %rax
    jz      1f
    mov     %r12, Q_NEXT(%r13,%rax)
    jmp     2f
1:  mov     %r12, S_Q_HEAD(%rbp)
    mov     S_WRITTEN(%rbp), %rax
    mov     %rax, S_Q_BASE(%rbp)
2:  mov     %r12, S_Q_TAIL(%rbp)
    add     %rbx, S_WRITTEN(%rbp)
    jmp     9f
8:  movq    $0, X23(%rsp)
    lea     X24(%rsp), %rsi
    mov     %rsp, %rdx
    mov     %r13, %rdi
    call    quic_stream_reset_local
9:  xor     %eax, %eax
    LEAVE   0, 0, 2
END_FUNCTION quic_on_stream_write
/* Preserve the next linked entry after removing the unaligned copy path. */
.space 30

/* quic_on_stream_close(event, state) -> status. Keep the zero lookup
 * status and set FIN_WANT only for a live handle. */
LOCAL_FUNCTION quic_on_stream_close
    push    %rbx
    UNWIND_PUSH %rbx
    sub     $16, %rsp
    UNWIND_ALLOC 16
    UNWIND_END_PROLOGUE
    mov     %rsi, %rbx
    lea     QUIC_EV_STREAM(%rdi), %rsi
    mov     %rbx, %rdi
    mov     %rsp, %rdx
    call    quic_stream
    mov     (%rsp), %rcx
    test    %rcx, %rcx
    jz      9f
    orq     $SF_FIN_WANT, S_FLAGS(%rbx,%rcx)
9:  UNWIND_BEGIN_EPILOGUE
    add     $16, %rsp
    UNWIND_FREE 16
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_on_stream_close

/* quic_on_stream_reset(event, state) -> status: the application resets the stream both ways with its code. */
LOCAL_FUNCTION quic_on_stream_reset
    push    %rbx
    UNWIND_PUSH %rbx
    sub     $16, %rsp
    UNWIND_ALLOC 16
    UNWIND_END_PROLOGUE
    mov     %rdi, 8(%rsp)
    mov     %rsi, %rbx
    lea     QUIC_EV_STREAM(%rdi), %rsi
    mov     %rbx, %rdi
    mov     %rsp, %rdx
    call    quic_stream
    mov     (%rsp), %rcx
    test    %rcx, %rcx
    jz      9f
    mov     %rbx, %rdi
    mov     %rsp, %rsi
    mov     8(%rsp), %rdx
    add     $QUIC_EV_CODE, %rdx
    call    quic_stream_reset_local
9:  UNWIND_BEGIN_EPILOGUE
    add     $16, %rsp
    UNWIND_FREE 16
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_on_stream_reset

/*
 * quic_stream_reset_local(state, stream_offset, code) -> status: RESET_STREAM and STOP_SENDING with
 * the code go out; the queue is dropped; the peer's data is no longer heard.
 * The application is not told.
 */
LOCAL_FUNCTION quic_stream_reset_local
    sub     $8, %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    add     %rdi, %rcx
    mov     (%rdx), %rax
    mov     %rax, S_APP_CODE(%rcx)
    mov     S_FLAGS(%rcx), %rax
    test    $SF_RESET, %rax
    jnz     9f
    or      $(SF_RESET | SF_RESET_SEND | SF_TOLD_RESET), %rax
    test    $SF_RX_DONE, %rax
    jnz     1f
    or      $(SF_STOP_SEND | SF_RX_DONE), %rax
1:  and     $~(SF_TELL_RESET | SF_TELL_FIN), %rax
    mov     %rax, S_FLAGS(%rcx)
    call    quic_stream_drop
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $8, %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_reset_local
/* Keep the next linked entry stable after reducing the frame. */
.space 16

/* quic_stream_drop(state, stream_offset) -> status. */
LOCAL_FUNCTION quic_stream_drop
    sub     $24, %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    add     %rdi, %rax
    mov     %rdi, 0(%rsp)
    mov     %rax, 8(%rsp)
1:  mov     8(%rsp), %rcx
    mov     S_Q_HEAD(%rcx), %rdx
    test    %rdx, %rdx
    jz      2f
    mov     0(%rsp), %rdi
    mov     Q_NEXT(%rdi,%rdx), %rax
    mov     %rax, S_Q_HEAD(%rcx)
    mov     %rdx, 16(%rsp)
    lea     16(%rsp), %rsi
    call    quic_heap_free
    jmp     1b
2:  movq    $0, S_Q_TAIL(%rcx)
    movq    $0, S_NLOST(%rcx)
    testq   $SF_RX_DONE, S_FLAGS(%rcx)
    jz      3f
    mov     0(%rsp), %rdi
    sub     %rdi, %rcx
    mov     %rcx, 16(%rsp)
    lea     16(%rsp), %rsi
    call    quic_stream_drop_rx
3:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $24, %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_drop

/* quic_stream_drop_rx(state, stream_offset) -> status. */
LOCAL_FUNCTION quic_stream_drop_rx
    sub     $24, %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    add     %rdi, %rax
    mov     %rdi, 0(%rsp)
    mov     %rax, 8(%rsp)
1:  mov     8(%rsp), %rcx
    mov     S_RX_HEAD(%rcx), %rdx
    test    %rdx, %rdx
    jz      2f
    mov     0(%rsp), %rdi
    mov     R_NEXT(%rdi,%rdx), %rax
    mov     %rax, S_RX_HEAD(%rcx)
    mov     %rdx, 16(%rsp)
    lea     16(%rsp), %rsi
    call    quic_heap_free
    jmp     1b
2:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $24, %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_drop_rx

/* ---------------------------------------------------------------- Acknowledged and lost data */

/*
 * quic_stream_acked(state, request) -> status. Add the exact ACK interval,
 * advance the contiguous prefix, and reschedule any omitted data range.
 */
LOCAL_FUNCTION quic_stream_acked
    ENTER   0, 0, 2
    mov     %rdi, 32(%rsp)
    mov     QSA_STREAM(%rsi), %rax
    mov     %rax, 24(%rsp)
    lea     (%rdi,%rax), %rbp
    mov     QSA_START(%rsi), %r12
    mov     QSA_LENGTH(%rsi), %r13
    add     %r12, %r13
    testb   $(SF_RESET >> 8), (S_FLAGS + 1)(%rbp)
    jnz     9f
    lea     S_NACKS(%rbp), %rbx
    cmpb    $0, QSA_FIN(%rsi)
    je      1f
    orb     $SF_FIN_SENT, S_FLAGS(%rbp)
    orb     $128, 7(%rbx)                    /* the FIN is acknowledged: kept in S_NACKS bit 63 */
1:  mov     %rbx, %rdi
    mov     %r12, (%rsp)
    mov     %r13, 8(%rsp)
    movq    $S_ACKS_CAP, 16(%rsp)
    mov     %rsp, %rsi
    call    quic_ranges_add
    cmp     $QUIC_BUFFER_TOO_SMALL, %rax
    jne     5f
    mov     S_ACKED(%rbp), %rax
    cmp     %rax, %r12
    ja      2f
    cmp     %rax, %r13                     /* a contiguous ACK consumes no slot */
    cmova   %r13, %rax
    mov     %rax, S_ACKED(%rbp)
    jmp     5f
2:  mov     (S_ACKS - S_NACKS + 16 * (S_ACKS_CAP - 1))(%rbx), %rax
    cmp     %rax, %r12
    jae     3f                             /* omit the incoming latest range */
    mov     %rax, %r12                     /* retain the incoming range, omit the old latest */
    mov     (S_ACKS - S_NACKS + 16 * (S_ACKS_CAP - 1) + 8)(%rbx), %r13
    movb    $(S_ACKS_CAP - 1), (%rbx)
    mov     %rbx, %rdi
    mov     %rsp, %rsi
    call    quic_ranges_add
3:  mov     32(%rsp), %rdi
    lea     24(%rsp), %rsi
    call    quic_stream_advance
    mov     %rbp, %rdi
    mov     %rsp, %rsi
    mov     %r12, QSL_START(%rsi)
    mov     %r13, QSL_END(%rsi)
    mov     %rax, QSL_FIN(%rsi)            /* advance returned zero, FIN is already acknowledged */
    call    quic_stream_lost
    jmp     9f
5:  mov     32(%rsp), %rdi
    lea     24(%rsp), %rsi
    call    quic_stream_advance
9:  xor     %eax, %eax
    LEAVE   0, 0, 2
END_FUNCTION quic_stream_acked

/*
 * quic_stream_advance(state, streamOffset) -> status. Consume the contiguous
 * ACK prefix, release fully acknowledged chunks and mark completed FINs.
 */
LOCAL_FUNCTION quic_stream_advance
    sub     $40, %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    add     %rdi, %rax
    mov     %rdi, 0(%rsp)
    mov     %rax, 8(%rsp)
1:  mov     8(%rsp), %rcx
    cmpb    $0, S_NACKS(%rcx)
    je      3f
    mov     S_ACKED(%rcx), %rax
    cmp     S_ACKS(%rcx), %rax
    jb      3f
    mov     (S_ACKS + 8)(%rcx), %rdx
    cmp     %rdx, %rax
    cmovb   %rdx, %rax
    mov     %rax, S_ACKED(%rcx)
    lea     S_NACKS(%rcx), %rdi
    xor     %eax, %eax
    mov     %rax, 16(%rsp)
    movq    $S_ACKS_CAP, 24(%rsp)
    lea     16(%rsp), %rsi
    call    quic_ranges_remove
    jmp     1b
3:  mov     8(%rsp), %rcx
    mov     S_Q_HEAD(%rcx), %rdx
    test    %rdx, %rdx
    jz      5f
    mov     0(%rsp), %rdi
    mov     Q_LEN(%rdi,%rdx), %rax
    add     S_Q_BASE(%rcx), %rax
    cmp     S_ACKED(%rcx), %rax
    ja      5f
    mov     %rax, S_Q_BASE(%rcx)
    mov     Q_NEXT(%rdi,%rdx), %rax
    mov     %rax, S_Q_HEAD(%rcx)
    test    %rax, %rax
    jnz     4f
    mov     %rax, S_Q_TAIL(%rcx)
4:  mov     %rdx, 16(%rsp)
    lea     16(%rsp), %rsi
    call    quic_heap_free
    jmp     3b
5:  cmpq    $0, S_NACKS(%rcx)
    jns     9f
    mov     S_ACKED(%rcx), %rax
    cmp     S_WRITTEN(%rcx), %rax
    jb      9f
    orq     $SF_FIN_ACKED, S_FLAGS(%rcx)
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $40, %rsp
    UNWIND_FREE 40
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_advance

/*
 * quic_stream_lost(stream, request) -> status. A STREAM frame was lost.
 * the part not yet acknowledged joins the lost ranges, and a FIN goes out again.
 * rbp stream, r12 start, r13 end.
 */
LOCAL_FUNCTION quic_stream_lost
    ENTER   32
    mov     %rdi, %rbp
    mov     QSL_START(%rsi), %r12
    mov     QSL_END(%rsi), %r13
    xor     %eax, %eax
    testl   $SF_RESET, S_FLAGS(%rbp)
    jnz     9f
    cmpq    $0, QSL_FIN(%rsi)
    jz      1f
    cmpq    $0, S_NACKS(%rbp)
    js      1f
    orq     $SF_FIN_LOST, S_FLAGS(%rbp)
1:  mov     S_ACKED(%rbp), %rcx
    cmp     %rcx, %r12
    cmovb   %rcx, %r12
    cmp     %r13, %r12
    jae     9f
    lea     S_NLOST(%rbp), %rdi
    mov     %r12, 32(%rsp)
    mov     %r13, 40(%rsp)
    movq    $S_LOST_CAP, 48(%rsp)
    lea     32(%rsp), %rsi
    call    quic_ranges_add
9:  LEAVE   32
END_FUNCTION quic_stream_lost

/* quic_stream_reset_acked(flags): mark the sending half terminal after a RESET_STREAM ACK. */
LOCAL_FUNCTION quic_stream_reset_acked
    UNWIND_END_PROLOGUE
    orq     $SF_FIN_ACKED, (%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION quic_stream_reset_acked

/* quic_ranges_add(list, request) -> status. The request holds start, end, capacity. */
LOCAL_FUNCTION quic_ranges_add
    UNWIND_END_PROLOGUE
    mov     16(%rsi), %r9
    cmp     $4, %r9
    je      1f
    cmp     $6, %r9
    jne     9f
1:  movzbl  (%rdi), %eax
    cmp     %r9, %rax
    ja      9f
    mov     8(%rsi), %rdx
    mov     (%rsi), %rsi
    cmp     %rdx, %rsi
    ja      9f
    lea     8(%rdi), %rcx
    mov     %rax, %r8
    shl     $4, %r8
    add     %rcx, %r8                       /* end of the active entries */
2:  cmp     %r8, %rcx
    je      5f
    cmp     %rsi, 8(%rcx)
    jae     3f
    add     $16, %rcx
    jmp     2b
3:  mov     (%rcx), %r10
    cmp     %rdx, %r10
    ja      5f
    cmp     %rsi, %r10
    cmovb   %r10, %rsi
    mov     8(%rcx), %r11
    cmp     %rdx, %r11
    cmova   %r11, %rdx
    lea     16(%rcx), %r9                  /* first slot after the splice */
4:  cmp     %r8, %r9
    je      7f
    cmp     %rdx, (%r9)
    ja      7f
    mov     8(%r9), %r11
    cmp     %rdx, %r11
    cmova   %r11, %rdx
    add     $16, %r9
    dec     %eax
    jmp     4b
5:  cmp     %r9, %rax
    je      6f
    inc     %eax
    mov     %r8, %r9
51: cmp     %rcx, %r9
    je      8f
    mov     -16(%r9), %r10
    mov     -8(%r9), %r11
    mov     %r10, (%r9)
    mov     %r11, 8(%r9)
    sub     $16, %r9
    jmp     51b
6:  cmp     $4, %r9
    jne     10f
    cmp     %r8, %rcx
    jne     61f
    sub     $16, %rcx
61: mov     -16(%r8), %r10
    cmp     %rsi, %r10
    cmovb   %r10, %rsi
    mov     -8(%r8), %r11
    cmp     %rdx, %r11
    cmova   %r11, %rdx
    lea     -8(%rcx), %rax
    sub     %rdi, %rax
    shr     $4, %rax
    inc     %eax
    mov     %r8, %r9
7:  lea     16(%rcx), %r10
    cmp     %r9, %r10
    je      8f
71: cmp     %r8, %r10
    je      8f
    cmp     %r8, %r9
    jne     72f
    sub     $16, %r9                       /* duplicate the old last entry in the vacated tail */
72: mov     (%r9), %r11
    mov     %r11, (%r10)
    mov     8(%r9), %r11
    mov     %r11, 8(%r10)
    add     $16, %r9
    add     $16, %r10
    jmp     71b
8:  mov     %rsi, (%rcx)
    mov     %rdx, 8(%rcx)
    mov     %al, (%rdi)
    xor     %eax, %eax
    ret
9:  mov     $QUIC_INVALID_ARGUMENT, %eax
    ret
10: mov     $QUIC_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION quic_ranges_add

/* quic_ranges_remove(list, selection) -> status: selection holds index, then capacity. */
LOCAL_FUNCTION quic_ranges_remove
    UNWIND_END_PROLOGUE
    movzbl  (%rdi), %ecx
    mov     (%rsi), %rdx
    cmp     8(%rsi), %rcx
    ja      3f
    cmp     %rcx, %rdx
    jae     3f
    lea     8(%rdi), %r9
1:  lea     1(%rdx), %r10
    cmp     %rcx, %r10
    jae     2f
    mov     %r10, %r11
    shl     $4, %r11
    add     %r9, %r11
    mov     (%r11), %rax
    mov     %rax, -16(%r11)
    mov     8(%r11), %rax
    mov     %rax, -8(%r11)
    mov     %r10, %rdx
    jmp     1b
2:  dec     %ecx
    mov     %cl, (%rdi)
    xor     %eax, %eax
    ret
3:  mov     $QUIC_INVALID_ARGUMENT, %eax
    ret
END_FUNCTION quic_ranges_remove

/* ---------------------------------------------------------------- Frames of the peer */

/*
 * quic_peer_stream(state, request, outcome) -> 0.
 * Request: connection offset, stream ID. Outcome: transport error, stream
 * offset (zero when ignored or rejected). Open missing peer streams in
 * order. Each successful allocation installs the new head, so the final
 * index directly identifies the requested stream (RFC 9000 section 3.2).
 */
LOCAL_FUNCTION quic_peer_stream
    ENTER   0
    mov     %rdi, %r15
    mov     %rdx, %r13
    mov     (%rsi), %rbx
    mov     %rbx, (%rsp)
    add     %rdi, %rbx
    mov     8(%rsi), %rbp
    xor     %ecx, %ecx
    test    $2, %bpl
    jnz     1f
    lea     8(%rsi), %rdx
    lea     C_STREAM_HEAD(%rbx), %rsi
    lea     8(%rsp), %rcx
    call    quic_stream_find
    mov     8(%rsp), %rcx
    cmp     $NONE, %rcx
    jne     9f
    xor     %ecx, %ecx
    mov     %rbp, %r12
    shr     $2, %r12
    and     $1, %ebp
    cmp     C_ROLE(%rbx), %rbp
    jne     2f
    cmp     C_LOCAL_OPEN(%rbx), %r12
    jb      9f
    mov     $ERR_STREAM_STATE, %eax
    jmp     9f
1:  mov     $ERR_STREAM_LIMIT, %eax
    jmp     9f
2:  cmp     C_PEER_MAX(%rbx), %r12
    jae     1b
    mov     C_PEER_OPEN(%rbx), %r14
    cmp     %r14, %r12
    jb      9f
3:  lea     (%rbp,%r14,4), %rax
    mov     %rax, 8(%rsp)
    movq    $0, 16(%rsp)
    mov     %r15, %rdi
    mov     %rsp, %rsi
    call    quic_stream_new
    test    %rax, %rax
    jnz     8f
    inc     %r14
    mov     %r14, C_PEER_OPEN(%rbx)
    cmp     %r14, %r12
    jae     3b
    imul    $S_SIZE, C_STREAM_HEAD(%rbx), %rcx
    add     ST_STREAM_OFF(%r15), %rcx
    jmp     9f
8:  mov     $ERR_INTERNAL, %eax
    xor     %ecx, %ecx
9:  mov     %rax, (%r13)
    mov     %rcx, 8(%r13)
    xor     %eax, %eax
    LEAVE   0
END_FUNCTION quic_peer_stream
/* Keep the linked receive limit checker at its published address. */
.space 48

/*
 * quic_rx_limits(stream, connection, receive, transport_error) -> 0.
 * The request holds the exclusive end and the final-size declaration flag.
 * Check both flow-control limits before committing the new high-water marks.
 */
LOCAL_FUNCTION quic_rx_limits
    UNWIND_END_PROLOGUE
    mov     (%rdx), %r8                    /* exclusive end */
    movabs  $(1 << 62), %rax
    cmp     %rax, %r8
    jae     6f
    mov     8(%rdx), %r9                   /* final-size declaration */
    mov     S_RX_FINAL(%rdi), %r10
    cmp     %r10, %r8
    ja      7f
    mov     S_RX_SEEN(%rdi), %r11
    test    %r9, %r9
    jz      2f
    cmp     $-1, %r10
    je      1f
    cmp     %r10, %r8
    jne     7f
1:  cmp     %r11, %r8
    jb      7f
2:  cmp     S_RX_MAX(%rdi), %r8
    ja      6f
    cmp     %r11, %r8
    jbe     3f
    mov     %r8, %rax
    sub     %r11, %rax
    add     C_RX_SEEN(%rsi), %rax
    jc      6f
    cmp     C_RX_MAX(%rsi), %rax
    ja      6f
    mov     %r8, S_RX_SEEN(%rdi)
    mov     %rax, C_RX_SEEN(%rsi)
3:  xor     %eax, %eax
    test    %r9, %r9
    jz      9f
    mov     %r8, S_RX_FINAL(%rdi)
    jmp     9f
6:  mov     $ERR_FLOW_CONTROL, %eax
    jmp     9f
7:  mov     $ERR_FINAL_SIZE, %eax
9:  mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_rx_limits

/*
 * quic_on_stream_frame(id, offset, data, len, fin) -> 0 or the error code: a
 * STREAM frame. Its bytes past those delivered join the segments of the
 * stream, in order, overlaps cut.
 * rbp stream, r12 offset, r13 data, X23 len, X24 fin, X25 end, X26 id.
 */
LOCAL_FUNCTION quic_on_stream_frame
    ENTER   32, 0, 2
    mov     %rsi, %r12
    mov     %rdx, %r13
    mov     %rcx, X23(%rsp)
    mov     %r8, 40(%rsp)
    mov     %rsi, %rax
    add     %rcx, %rax
    jc      7f
    mov     %rax, 32(%rsp)
    shr     $62, %rax
    jnz     7f
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 16(%rsp)
    mov     %rdi, 24(%rsp)
    mov     %r15, %rdi
    lea     16(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    quic_peer_stream
    mov     48(%rsp), %rax
    mov     56(%rsp), %rbp
    test    %rbp, %rbp
    jz      99f
    add     %r15, %rbp
    testq   $SF_RX_DONE, S_FLAGS(%rbp)
    jnz     9f                              /* reset: late data is not heard */
    mov     %rbp, %rdi
    mov     %rbx, %rsi
    lea     32(%rsp), %rdx
    lea     48(%rsp), %rcx
    call    quic_rx_limits
    mov     48(%rsp), %rax
    test    %rax, %rax
    jnz     99f
    mov     S_RX_DONE(%rbp), %rax           /* drop what is delivered */
    cmp     %rax, %r12
    jae     2f
    mov     %rax, %rcx
    sub     %r12, %rcx
    cmp     X23(%rsp), %rcx
    jae     9f
    add     %rcx, %r13
    sub     %rcx, X23(%rsp)
    mov     %rax, %r12
2:  cmpq    $0, X23(%rsp)
    je      9f
    mov     %rbp, %rdi
    mov     %r12, %rsi
    mov     %r13, %rdx
    mov     X23(%rsp), %rcx
    call    quic_segment_add
    jmp     99f
7:  mov     $ERR_FLOW_CONTROL, %eax
    jmp     99f
9:  xor     %eax, %eax
99: LEAVE   32, 0, 2
END_FUNCTION quic_on_stream_frame
.space 16

/*
 * quic_segment_add(stream, offset, data, len) -> 0, or ERR_INTERNAL when the
 * heap has no room: the bytes not held yet go into new segments in order.
 * rbp stream, r12 offset, r13 data, X23 end, X24 the link to the next segment,
 * X25 the segment there, X26 the end of the new segment.
 */
LOCAL_FUNCTION quic_segment_add
    ENTER   COPY_LOCALS + HEAP_ALLOC_LOCALS
    mov     %rdi, %rbp
    mov     %rsi, %r12
    mov     %rdx, %r13
    lea     (%rsi,%rcx), %rax
    mov     %rax, X23(%rsp)
    lea     S_RX_HEAD(%rbp), %rax
    mov     %rax, X24(%rsp)
1:  cmp     X23(%rsp), %r12
    jae     8f
    mov     X24(%rsp), %rax
    mov     (%rax), %rcx
    mov     %rcx, X25(%rsp)
    test    %rcx, %rcx
    jz      3f
    lea     (%r15,%rcx), %rax
    mov     R_OFFSET(%rax), %rdx
    mov     R_LEN(%rax), %r8
    add     %rdx, %r8
    cmp     %r8, %r12
    jb      2f
    lea     R_NEXT(%rax), %rcx              /* this segment ends before: on */
    mov     %rcx, X24(%rsp)
    jmp     1b
2:  cmp     %rdx, %r12
    jae     21f
    mov     %rdx, X26(%rsp)                 /* a new segment before it, up to its start */
    cmp     %rdx, X23(%rsp)
    jae     4f
    mov     X23(%rsp), %rcx
    mov     %rcx, X26(%rsp)
    jmp     4f
21: mov     %r8, %rcx                       /* inside it: skip what it holds */
    sub     %r12, %rcx
    add     %rcx, %r12
    add     %rcx, %r13
    lea     R_NEXT(%rax), %rcx
    mov     %rcx, X24(%rsp)
    jmp     1b
3:  mov     X23(%rsp), %rax                 /* past every segment */
    mov     %rax, X26(%rsp)
4:  mov     X26(%rsp), %rdi
    sub     %r12, %rdi
    add     $R_DATA, %rdi
    HEAP_ALLOC COPY_LOCALS
    test    %rax, %rax
    jz      7f
    lea     (%r15,%rax), %rcx
    mov     X25(%rsp), %rdx
    mov     %rdx, R_NEXT(%rcx)
    mov     %r12, R_OFFSET(%rcx)
    mov     X26(%rsp), %rdx
    sub     %r12, %rdx
    mov     %rdx, R_LEN(%rcx)
    mov     X24(%rsp), %r8
    mov     %rax, (%r8)
    lea     R_NEXT(%rcx), %r8
    mov     %r8, X24(%rsp)
    lea     R_DATA(%rcx), %rdi
    mov     %r13, %rsi
    COPY_BYTES 0
    mov     X26(%rsp), %rcx
    sub     %r12, %rcx
    add     %rcx, %r13
    mov     X26(%rsp), %r12
    jmp     1b
7:  mov     $ERR_INTERNAL, %eax
    jmp     9f
8:  xor     %eax, %eax
9:  LEAVE   COPY_LOCALS + HEAP_ALLOC_LOCALS
END_FUNCTION quic_segment_add

/*
 * quic_on_reset_stream(id, code, final) -> 0 or the error code: the peer reset
 * its side: the final size is checked and counted, the segments go, and the
 * application hears STREAM_RESET with the code. rbp stream, X23 code, X24 final.
 */
LOCAL_FUNCTION quic_on_reset_stream
    ENTER   32, 0, 1
    mov     %rsi, X23(%rsp)
    mov     %rdx, X24(%rsp)
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    mov     %rdi, 40(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    quic_peer_stream
    mov     48(%rsp), %rax
    mov     56(%rsp), %rbp
    test    %rbp, %rbp
    jz      99f
    add     %r15, %rbp
    testq   $SF_RX_DONE, S_FLAGS(%rbp)
    jnz     9f
    mov     X24(%rsp), %rax
    mov     %rax, 32(%rsp)
    movq    $1, 40(%rsp)
    mov     %rbp, %rdi
    mov     %rbx, %rsi
    lea     32(%rsp), %rdx
    lea     48(%rsp), %rcx
    call    quic_rx_limits
    mov     48(%rsp), %rax
    test    %rax, %rax
    jnz     99f
    mov     X24(%rsp), %rax
    mov     X23(%rsp), %rcx
    mov     %rcx, S_RESET_CODE(%rbp)
    mov     %rax, %rcx                      /* the bytes never delivered count as delivered */
    sub     S_RX_DONE(%rbp), %rcx
    add     %rcx, C_RX_DONE(%rbx)
    mov     %rax, S_RX_DONE(%rbp)
    mov     S_FLAGS(%rbp), %rax
    or      $(SF_RX_DONE | SF_TELL_RESET), %rax
    and     $~SF_TELL_FIN, %rax
    mov     %rax, S_FLAGS(%rbp)
    mov     %r15, %rdi
    lea     56(%rsp), %rsi
    call    quic_stream_drop_rx
9:  xor     %eax, %eax
99: LEAVE   32, 0, 1
END_FUNCTION quic_on_reset_stream

/* quic_on_stop_sending(state, request, outcome) -> status.
 * Forward the connection offset and ID, saving the application error across the call. */
LOCAL_FUNCTION quic_on_stop_sending
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    UNWIND_END_PROLOGUE
    mov     %rdi, %rbx
    mov     %rdx, %rbp
    mov     16(%rsi), %r12
    call    quic_peer_stream
    mov     8(%rbp), %rcx
    test    %rcx, %rcx
    jz      99f
    add     %rbx, %rcx
    mov     S_FLAGS(%rcx), %rdx
    test    $SF_RESET, %edx
    jnz     99f
    mov     %r12, S_RESET_CODE(%rcx)
    mov     %r12, S_APP_CODE(%rcx)
    or      $(SF_RESET | SF_RESET_SEND), %rdx
    test    $SF_TOLD_RESET, %edx
    jnz     1f
    or      $SF_TELL_RESET, %rdx
1:  mov     %rdx, S_FLAGS(%rcx)
    mov     %rbx, %rdi
    lea     8(%rbp), %rsi
    call    quic_stream_drop
99: UNWIND_BEGIN_EPILOGUE
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_on_stop_sending

/* quic_on_max_stream_data(state, request, outcome) -> status.
 * Forward the connection offset and ID, saving the send limit across the call. */
LOCAL_FUNCTION quic_on_max_stream_data
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    UNWIND_END_PROLOGUE
    mov     %rdi, %rbx
    mov     %rdx, %rbp
    mov     16(%rsi), %r12
    call    quic_peer_stream
    mov     8(%rbp), %rcx
    test    %rcx, %rcx
    jz      99f
    add     %rbx, %rcx
    mov     S_TX_MAX(%rcx), %rdx
    cmp     %r12, %rdx
    cmovb   %r12, %rdx
    mov     %rdx, S_TX_MAX(%rcx)
99: UNWIND_BEGIN_EPILOGUE
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_on_max_stream_data
.space 48  /* retain the placement of downstream linked functions */

/* ---------------------------------------------------------------- What the application hears */

/*
 * quic_stream_tell(stream) -> 1 when the stream is over and freed; else 0
 * after STREAM_OPENED, STREAM_DATA of the bytes in order, STREAM_FIN,
 * STREAM_RESET and STREAM_ACKED go out while the action room allows; new
 * credit is given.
 * rbx the connection. rbp stream, r12 the next segment or an action,
 * r13 the segment, X24 the bytes, X25 the action.
 */
LOCAL_FUNCTION quic_stream_tell
    ENTER   COPY_LOCALS + HEAP_FREE_LOCALS + 32
    mov     %rdi, %rbp
    testq   $SF_TELL_OPEN, S_FLAGS(%rbp)
    jz      1f
    cmpq    $-1, S_ID(%rbp)
    jne     11f
    testq   $SF_LOCAL, S_FLAGS(%rbp)
    jz      1f
11: mov     SC_ACTIONS(%r14), %rdi
    lea     SC_RESERVE(%r14), %rsi
    lea     SC_ROOM(%r14), %rdx
    call    quic_room
    mov     SC_ROOM(%r14), %rax
    cmp     $QUIC_ACT_OPENED_SIZE, %rax
    jb      8f
    mov     $QUIC_ACTION_STREAM_OPENED, %edi
    mov     $QUIC_ACT_OPENED_SIZE, %esi
    APPEND_ACTION (32 + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mov     %rax, %r12
    mov     %r15, %rdi
    mov     %rbp, %rsi
    lea     QUIC_ACT_STREAM(%r12), %rdx
    call    quic_stream_handle
    mov     %r15, %rdi
    mov     %rbx, %rsi
    lea     QUIC_ACT_S_CONN(%r12), %rdx
    call    quic_conn_handle
    mov     S_TAG(%rbp), %rax
    mov     %rax, QUIC_ACT_S_TAG(%r12)
    andq    $~SF_TELL_OPEN, S_FLAGS(%rbp)
1:  testq   $SF_TELL_OPEN, S_FLAGS(%rbp)    /* data in order */
    jnz     8f
2:  mov     S_RX_HEAD(%rbp), %r12
    test    %r12, %r12
    jz      4f
    lea     (%r15,%r12), %r13
    mov     R_OFFSET(%r13), %rax
    cmp     S_RX_DONE(%rbp), %rax
    jne     4f
    mov     SC_ACTIONS(%r14), %rdi
    lea     SC_RESERVE(%r14), %rsi
    lea     SC_ROOM(%r14), %rdx
    call    quic_room
    mov     SC_ROOM(%r14), %rax
    cmp     $(QUIC_ACT_S_DATA + 8), %rax
    jbe     8f
    sub     $(QUIC_ACT_S_DATA + 8), %rax
    mov     R_LEN(%r13), %rcx
    cmp     %rax, %rcx
    jbe     21f                             /* the bytes that fit */
    mov     %rax, %rcx
21: mov     %rcx, X24(%rsp)
    lea     (QUIC_ACT_S_DATA + 7)(%rcx), %rsi
    and     $-8, %rsi
    mov     $QUIC_ACTION_STREAM_DATA, %edi
    APPEND_ACTION (32 + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mov     %rax, X25(%rsp)
    mov     X25(%rsp), %rcx
    mov     %r15, %rdi
    mov     %rbp, %rsi
    lea     QUIC_ACT_STREAM(%rcx), %rdx
    call    quic_stream_handle
    mov     X25(%rsp), %rcx
    mov     X24(%rsp), %rdx
    mov     %rdx, QUIC_ACT_S_COUNT(%rcx)
    lea     QUIC_ACT_S_DATA(%rcx), %rdi
    lea     R_DATA(%r13), %rsi
    COPY_BYTES 0
    mov     X24(%rsp), %rax
    add     %rax, S_RX_DONE(%rbp)
    add     %rax, C_RX_DONE(%rbx)
    mov     R_LEN(%r13), %rcx
    cmp     %rcx, %rax
    jb      3f
    mov     R_NEXT(%r13), %rcx              /* the whole segment went */
    mov     %rcx, S_RX_HEAD(%rbp)
    mov     %r12, %rdi
    HEAP_FREE COPY_LOCALS
    jmp     2b
3:  sub     %rax, %rcx                      /* part of it: move the rest down */
    mov     %rcx, R_LEN(%r13)
    add     %rax, R_OFFSET(%r13)
    lea     R_DATA(%r13), %rdi
    lea     (%rdi,%rax), %rsi
    mov     %rcx, %rdx
    MOVE_BYTES_FORWARD
    jmp     8f
4:  mov     S_FLAGS(%rbp), %rax             /* FIN */
    test    $(SF_TOLD_FIN | SF_TOLD_RESET), %rax
    jnz     5f
    mov     S_RX_FINAL(%rbp), %rcx
    cmp     S_RX_DONE(%rbp), %rcx
    jne     5f
    mov     SC_ACTIONS(%r14), %rdi
    lea     SC_RESERVE(%r14), %rsi
    lea     SC_ROOM(%r14), %rdx
    call    quic_room
    mov     SC_ROOM(%r14), %rax
    cmp     $QUIC_ACT_FIN_SIZE, %rax
    jb      8f
    mov     $QUIC_ACTION_STREAM_FIN, %edi
    mov     $QUIC_ACT_FIN_SIZE, %esi
    APPEND_ACTION (32 + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mov     %rax, %r12
    mov     %r15, %rdi
    mov     %rbp, %rsi
    lea     QUIC_ACT_STREAM(%r12), %rdx
    call    quic_stream_handle
    orq     $(SF_TOLD_FIN | SF_RX_DONE), S_FLAGS(%rbp)
5:  testq   $SF_TELL_RESET, S_FLAGS(%rbp)   /* RESET */
    jz      6f
    mov     SC_ACTIONS(%r14), %rdi
    lea     SC_RESERVE(%r14), %rsi
    lea     SC_ROOM(%r14), %rdx
    call    quic_room
    mov     SC_ROOM(%r14), %rax
    cmp     $QUIC_ACT_RESET_SIZE, %rax
    jb      8f
    mov     $QUIC_ACTION_STREAM_RESET, %edi
    mov     $QUIC_ACT_RESET_SIZE, %esi
    APPEND_ACTION (32 + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mov     %rax, %r12
    mov     %r15, %rdi
    mov     %rbp, %rsi
    lea     QUIC_ACT_STREAM(%r12), %rdx
    call    quic_stream_handle
    mov     S_RESET_CODE(%rbp), %rax
    mov     %rax, QUIC_ACT_S_CODE(%r12)
    mov     S_FLAGS(%rbp), %rax
    and     $~SF_TELL_RESET, %rax
    or      $SF_TOLD_RESET, %rax
    mov     %rax, S_FLAGS(%rbp)
6:  mov     S_ACKED(%rbp), %rax             /* bytes the peer acknowledged */
    cmp     S_ACK_TOLD(%rbp), %rax
    je      61f
    mov     SC_ACTIONS(%r14), %rdi
    lea     SC_RESERVE(%r14), %rsi
    lea     SC_ROOM(%r14), %rdx
    call    quic_room
    mov     SC_ROOM(%r14), %rax
    cmp     $QUIC_ACT_ACKED_SIZE, %rax
    jb      8f
    mov     $QUIC_ACTION_STREAM_ACKED, %edi
    mov     $QUIC_ACT_ACKED_SIZE, %esi
    APPEND_ACTION (32 + COPY_LOCALS + HEAP_FREE_LOCALS), 8f
    mov     %rax, %r12
    mov     %r15, %rdi
    mov     %rbp, %rsi
    lea     QUIC_ACT_STREAM(%r12), %rdx
    call    quic_stream_handle
    mov     S_ACKED(%rbp), %rax
    mov     %rax, %rcx
    sub     S_ACK_TOLD(%rbp), %rcx
    mov     %rcx, QUIC_ACT_S_COUNT(%r12)
    mov     %rax, S_ACK_TOLD(%rbp)
61: lea     ST_CONFIG(%r15), %rdi
    mov     %rbx, %rsi
    mov     %rbp, %rdx
    call    quic_stream_credit
    mov     S_FLAGS(%rbp), %rax             /* over both ways? */
    test    $SF_FIN_ACKED, %rax
    jz      8f
    test    $SF_RX_DONE, %rax
    jz      8f
    test    $(SF_TOLD_FIN | SF_TOLD_RESET), %rax
    jz      8f
    test    $(SF_TELL_RESET | SF_RESET_SEND | SF_STOP_SEND), %rax
    jnz     8f
    test    $SF_LOCAL, %rax
    jnz     7f
    mov     C_PEER_DONE(%rbx), %rax         /* a stream of the peer is over: room for one more */
    inc     %rax
    mov     %rax, C_PEER_DONE(%rbx)
    CFG     %rcx, QUIC_CFG_MAX_STREAMS
    add     %rax, %rcx
    cmp     C_PEER_MAX(%rbx), %rcx
    jbe     7f
    mov     %rcx, C_PEER_MAX(%rbx)
    orq     $CF_MAX_STREAMS, C_FLAGS(%rbx)
7:  sub     %r15, %rbp
    mov     %rbp, (%rsp)
    mov     %rsp, %rsi
    mov     %r15, %rdi
    call    quic_stream_free
    mov     $1, %eax
    jmp     9f
8:  xor     %eax, %eax
9:  LEAVE   COPY_LOCALS + HEAP_FREE_LOCALS + 32
END_FUNCTION quic_stream_tell

/*
 * quic_stream_credit(config, connection, stream) -> status.
 * Update the receive limits (RFC 9000 §§4.1–4.2).
 */
LOCAL_FUNCTION quic_stream_credit
    UNWIND_END_PROLOGUE
    movabs  $((1 << 62) - 1), %r11
    mov     S_FLAGS(%rdx), %rax
    test    $SF_RX_DONE, %rax
    jnz     1f
    cmpq    $-1, S_RX_FINAL(%rdx)
    jne     1f
    mov     QUIC_CFG_STREAM_DATA(%rdi), %rcx
    mov     S_RX_DONE(%rdx), %r8
    mov     S_RX_MAX(%rdx), %r9
    mov     %r9, %r10
    sub     %r8, %r10
    add     %rcx, %r8
    cmp     %r11, %r8
    jbe     2f
    mov     %r11, %r8
2:  shr     $1, %rcx
    cmp     %rcx, %r10
    ja      1f
    cmp     %r9, %r8
    jbe     1f
    mov     %r8, S_RX_MAX(%rdx)
    or      $SF_MSD, %rax
    mov     %rax, S_FLAGS(%rdx)
1:  mov     QUIC_CFG_MAX_DATA(%rdi), %rcx
    mov     C_RX_DONE(%rsi), %r8
    mov     C_RX_MAX(%rsi), %r9
    mov     %r9, %r10
    sub     %r8, %r10
    add     %rcx, %r8
    cmp     %r11, %r8
    jbe     3f
    mov     %r11, %r8
3:  shr     $1, %rcx
    cmp     %rcx, %r10
    ja      9f
    cmp     %r9, %r8
    jbe     9f
    mov     %r8, C_RX_MAX(%rsi)
    mov     C_FLAGS(%rsi), %rax
    or      $CF_MAX_DATA, %rax
    mov     %rax, C_FLAGS(%rsi)
9:  xor     %eax, %eax
    ret
END_FUNCTION quic_stream_credit

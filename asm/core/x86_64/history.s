/*
 * quic_history_reserve(state, request): reserve new chronological entries.
 * On pressure, retain only the suffix after the oldest eligible live
 * endpoint, then compact or allocate before publishing any state change.
 */
LOCAL_FUNCTION quic_history_reserve
    ENTER   0
    mov     %rdi, %r15
    mov     QHR_SLOTS(%rsi), %rbx
    test    %rbx, %rbx
    jz      9f
    cmp     ST_HEAP_SIZE(%r15), %rbx
    ja      8f
    mov     QHR_CONN(%rsi), %rbp
    add     %r15, %rbp
    mov     C_SENT(%rbp), %r8
    add     %r15, %r8                      /* ring base */
    mov     C_SENT_CAP(%rbp), %r12
    shl     $7, %r12
    add     %r8, %r12                      /* descriptor */
    mov     QPH_OFFSET(%r12), %r13
    mov     QPH_CAP(%r12), %rax
    mov     %rax, X23(%rsp)
    mov     QPH_COUNT(%r12), %rax
    mov     %rax, X24(%rsp)
    mov     X23(%rsp), %rcx
    sub     %rax, %rcx
    cmp     %rcx, %rbx
    jbe     9f

    /* Scan the chronological ring, wrapping at the descriptor. */
    mov     C_RTT_FIRST(%rbp), %r9
    mov     C_SENT_HEAD(%rbp), %r10
    mov     C_SENT_COUNT(%rbp), %r11
    shl     $7, %r10
    add     %r8, %r10
    lea     (%r15,%r13), %rax
    mov     %rax, X25(%rsp)                /* first retained history entry */
    cmp     $NONE, %r9
    je      2f
1:  test    %r11, %r11
    jz      2f
    mov     SR_INFO(%r10), %rax
    shr     $24, %rax
    and     $(SRF_LIVE | SRF_ELICIT), %eax
    cmp     $(SRF_LIVE | SRF_ELICIT), %eax
    jne     11f
    mov     SR_TIME(%r10), %rdx
    cmp     %r9, %rdx
    ja      3f
11: add     $SR_SIZE, %r10
    cmp     %r12, %r10
    cmove   %r8, %r10
    dec     %r11
    jmp     1b

2:  movq    $0, X24(%rsp)
    jmp     4f
3:  cmpq    $0, X24(%rsp)
    je      4f
    mov     X25(%rsp), %rax
    cmp     %rdx, QPH_TIME(%rax)
    ja      4f
    addq    $QPH_ENTRY_SIZE, X25(%rsp)
    decq    X24(%rsp)
    jmp     3b

4:  mov     %rbx, %rdi
    add     X24(%rsp), %rdi
    mov     %r13, X26(%rsp)
    cmp     X23(%rsp), %rdi
    jbe     5f
    imul    $QPH_ENTRY_SIZE, %rdi, %rdi
    call    quic_heap_alloc
    test    %rax, %rax
    jz      8f
    mov     %rax, X26(%rsp)
    mov     (HB_ORDER - HB_HEADER)(%r15,%rax), %ecx
    mov     $1, %eax
    shl     %cl, %rax
    sub     $HB_HEADER, %rax
    xor     %edx, %edx
    mov     $QPH_ENTRY_SIZE, %ecx
    div     %rcx
    mov     %rax, X23(%rsp)

5:  mov     X26(%rsp), %rdi
    add     %r15, %rdi
    mov     X25(%rsp), %rsi
    cmp     %rdi, %rsi
    je      7f
    mov     X24(%rsp), %rcx
6:  test    %rcx, %rcx
    jz      7f
    mov     QPH_PN(%rsi), %rax
    mov     QPH_TIME(%rsi), %rdx
    mov     QPH_INFO(%rsi), %r8
    mov     %rax, QPH_PN(%rdi)
    mov     %rdx, QPH_TIME(%rdi)
    mov     %r8, QPH_INFO(%rdi)
    add     $QPH_ENTRY_SIZE, %rsi
    add     $QPH_ENTRY_SIZE, %rdi
    dec     %rcx
    jmp     6b

7:  mov     X26(%rsp), %rax
    mov     %rax, QPH_OFFSET(%r12)
    mov     X23(%rsp), %rcx
    mov     %rcx, QPH_CAP(%r12)
    mov     X24(%rsp), %rcx
    mov     %rcx, QPH_COUNT(%r12)
    cmp     %r13, %rax
    je      9f
    mov     %r13, %rdi
    call    quic_heap_free
9:  xor     %eax, %eax
    jmp     10f
8:  mov     $QUIC_BUFFER_TOO_SMALL, %eax
10: LEAVE   0
END_FUNCTION quic_history_reserve

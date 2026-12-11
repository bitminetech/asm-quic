/*
 * Helpers of the core: the state heap, random bytes, actions, slots and
 * handles, and the variable-length integers of QUIC (RFC 9000 section 16).
 * r15 holds the state and r14 the scratch of the step.
 */

/* ---------------------------------------------------------------- Heap: a buddy allocator over the heap part */

/*
 * quic_heap_alloc(n) -> the state offset of n usable bytes, or 0 when no
 * block is free. Blocks are 2^order bytes with a 16-byte header; free
 * blocks sit on one doubly linked list for each order. A leaf.
 * r8 heap base, r9 order, r10 top order, r11 order found, rdx block,
 * rsi lists, rdi the block's address.
 */
LOCAL_FUNCTION quic_heap_alloc
    UNWIND_END_PROLOGUE
    mov     ST_HEAP_OFF(%r15), %r8
    add     %r15, %r8
    bsf     ST_HEAP_SIZE(%r15), %r10        /* the top order */
    lea     (HB_HEADER - 1)(%rdi), %rcx
    bsr     %rcx, %r9
    inc     %r9                             /* the order that holds n + 16 */
    mov     $HEAP_MIN_ORDER, %ecx
    cmp     %rcx, %r9
    cmovb   %rcx, %r9
    xor     %eax, %eax
    cmp     %r10, %r9
    ja      9f
    mov     %r9, %r11
    lea     ST_HEAP_FREE(%r15), %rsi
1:  cmp     %r10, %r11
    ja      9f
    mov     (%rsi,%r11,8), %rdx
    cmp     $NONE, %rdx
    jne     2f
    inc     %r11
    jmp     1b
2:  lea     (%r8,%rdx), %rdi                /* take the block off its list */
    mov     HB_NEXT(%rdi), %rcx
    mov     %rcx, (%rsi,%r11,8)
    cmp     $NONE, %rcx
    je      3f
    movq    $NONE, HB_PREV(%r8,%rcx)
3:  cmp     %r9, %r11                       /* split down to the order asked for */
    jbe     4f
    dec     %r11
    mov     %r11, %rcx
    mov     $1, %eax
    shl     %cl, %rax
    add     %rdx, %rax                      /* the upper half becomes free */
    movl    %r11d, HB_ORDER(%r8,%rax)
    movl    $1, HB_FREE(%r8,%rax)
    mov     (%rsi,%r11,8), %rcx
    mov     %rcx, HB_NEXT(%r8,%rax)
    movq    $NONE, HB_PREV(%r8,%rax)
    cmp     $NONE, %rcx
    je      31f
    mov     %rax, HB_PREV(%r8,%rcx)
31: mov     %rax, (%rsi,%r11,8)
    jmp     3b
4:  movl    %r9d, HB_ORDER(%rdi)
    movl    $0, HB_FREE(%rdi)
    mov     %r9, %rcx
    mov     $1, %eax
    shl     %cl, %rax
    add     %rax, ST_HEAP_USED(%r15)
    mov     %rdi, %rax
    sub     %r15, %rax
    add     $HB_HEADER, %rax
9:  ret
END_FUNCTION quic_heap_alloc

/*
 * quic_heap_free(offset): returns a block from quic_heap_alloc, joining it with
 * its free buddies. Offset 0 does nothing. A leaf.
 * r8 heap base, r9 order, r10 top order, rdx block, rsi lists, rax buddy,
 * r11 the buddy's address.
 */
LOCAL_FUNCTION quic_heap_free
    UNWIND_END_PROLOGUE
    test    %rdi, %rdi
    jz      9f
    mov     ST_HEAP_OFF(%r15), %r8
    mov     %rdi, %rdx
    sub     %r8, %rdx
    sub     $HB_HEADER, %rdx
    add     %r15, %r8
    bsf     ST_HEAP_SIZE(%r15), %r10
    lea     ST_HEAP_FREE(%r15), %rsi
    movl    HB_ORDER(%r8,%rdx), %r9d
    mov     %r9, %rcx
    mov     $1, %eax
    shl     %cl, %rax
    sub     %rax, ST_HEAP_USED(%r15)
1:  cmp     %r10, %r9
    jae     3f
    mov     %r9, %rcx
    mov     $1, %eax
    shl     %cl, %rax
    xor     %rdx, %rax                      /* the buddy */
    lea     (%r8,%rax), %r11
    cmpl    $0, HB_FREE(%r11)
    je      3f
    movl    HB_ORDER(%r11), %ecx
    cmp     %r9, %rcx
    jne     3f
    mov     HB_NEXT(%r11), %rcx             /* take the buddy off its list */
    mov     HB_PREV(%r11), %rdi
    cmp     $NONE, %rdi
    je      11f
    mov     %rcx, HB_NEXT(%r8,%rdi)
    jmp     12f
11: mov     %rcx, (%rsi,%r9,8)
12: cmp     $NONE, %rcx
    je      13f
    mov     %rdi, HB_PREV(%r8,%rcx)
13: movl    $0, HB_FREE(%r11)
    cmp     %rdx, %rax
    cmovb   %rax, %rdx
    inc     %r9
    jmp     1b
3:  lea     (%r8,%rdx), %rdi                /* push the joined block */
    movl    %r9d, HB_ORDER(%rdi)
    movl    $1, HB_FREE(%rdi)
    mov     (%rsi,%r9,8), %rcx
    mov     %rcx, HB_NEXT(%rdi)
    movq    $NONE, HB_PREV(%rdi)
    cmp     $NONE, %rcx
    je      4f
    mov     %rdx, HB_PREV(%r8,%rcx)
4:  mov     %rdx, (%rsi,%r9,8)
9:  ret
END_FUNCTION quic_heap_free

/* quic_heap_room(order, room) -> status. Order is u32, room is u64. */
LOCAL_FUNCTION quic_heap_room
    UNWIND_END_PROLOGUE
    movl    (%rdi), %ecx
    mov     $1, %eax
    shl     %cl, %rax
    sub     $HB_HEADER, %rax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION quic_heap_room


/* ---------------------------------------------------------------- Random bytes */

/*
 * quic_random(dst, n): n bytes from the DRBG: SHA-256(key || counter) blocks,
 * the counter going up by one for each block.
 * Extra: 32(%rsp) the ByteList (64 bytes), 96(%rsp) the block.
 */
LOCAL_FUNCTION quic_random
    ENTER   COPY_LOCALS, 96
    mov     %rdi, %rbp
    mov     %rsi, %r12
1:  test    %r12, %r12
    jz      9f
    movq    $64, 32(%rsp)
    movq    $QUIC_BL_FIXED, 40(%rsp)
    movq    $40, 48(%rsp)
    mov     ST_DRBG_KEY(%r15), %rax
    mov     %rax, 56(%rsp)
    mov     (ST_DRBG_KEY + 8)(%r15), %rax
    mov     %rax, 64(%rsp)
    mov     (ST_DRBG_KEY + 16)(%r15), %rax
    mov     %rax, 72(%rsp)
    mov     (ST_DRBG_KEY + 24)(%r15), %rax
    mov     %rax, 80(%rsp)
    mov     ST_DRBG_COUNT(%r15), %rax
    mov     %rax, 88(%rsp)
    inc     %rax
    mov     %rax, ST_DRBG_COUNT(%r15)
    lea     32(%rsp), %rdi
    lea     96(%rsp), %rsi
    CALL_GLOBAL crypto_sha256
    mov     $32, %edx
    cmp     %rdx, %r12
    cmovb   %r12, %rdx
    sub     %rdx, %r12
    mov     %rbp, %rdi
    lea     96(%rsp), %rsi
    COPY_BYTES 0, 96
    mov     %rax, %rbp
    jmp     1b
9:  LEAVE   COPY_LOCALS, 96
END_FUNCTION quic_random

/* quic_reseed(entropy): the DRBG key becomes SHA-256(key || the 32 entropy bytes). */
LOCAL_FUNCTION quic_reseed
    ENTER   0, 96
    movq    $88, 32(%rsp)
    movq    $QUIC_BL_FIXED, 40(%rsp)
    movq    $64, 48(%rsp)
    mov     ST_DRBG_KEY(%r15), %rax
    mov     %rax, 56(%rsp)
    mov     (ST_DRBG_KEY + 8)(%r15), %rax
    mov     %rax, 64(%rsp)
    mov     (ST_DRBG_KEY + 16)(%r15), %rax
    mov     %rax, 72(%rsp)
    mov     (ST_DRBG_KEY + 24)(%r15), %rax
    mov     %rax, 80(%rsp)
    mov     (%rdi), %rax
    mov     %rax, 88(%rsp)
    mov     8(%rdi), %rax
    mov     %rax, 96(%rsp)
    mov     16(%rdi), %rax
    mov     %rax, 104(%rsp)
    mov     24(%rdi), %rax
    mov     %rax, 112(%rsp)
    lea     32(%rsp), %rdi
    lea     ST_DRBG_KEY(%r15), %rsi
    CALL_GLOBAL crypto_sha256
    LEAVE   0, 96
END_FUNCTION quic_reseed

/* ---------------------------------------------------------------- Actions and time */

/*
 * quic_action(kind, size) -> the new action, zeroed, with size and kind set;
 * 0 when the action list has no room. size is a multiple of 8.
 */
LOCAL_FUNCTION quic_action
    ENTER   ZERO_LOCALS
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     SC_ACTIONS(%r14), %r12
    mov     QUIC_BL_COUNT(%r12), %rax
    mov     QUIC_BL_SIZE(%r12), %rcx
    sub     $QUIC_BL_FIXED, %rcx
    sub     %rax, %rcx
    cmp     %rbp, %rcx
    jb      8f
    lea     QUIC_BL_FIXED(%r12,%rax), %r13
    add     %rbp, %rax
    mov     %rax, QUIC_BL_COUNT(%r12)
    mov     %r13, %rdi
    mov     %rbp, %rsi
    ZERO_BYTES 0
    mov     %rbp, QUIC_ACT_SIZE(%r13)
    mov     %rbx, QUIC_ACT_KIND(%r13)
    mov     %r13, %rax
    jmp     9f
8:  xor     %eax, %eax
9:  LEAVE   ZERO_LOCALS
END_FUNCTION quic_action

/* quic_room(actions, reserve, result) -> status. A leaf. */
LOCAL_FUNCTION quic_room
    UNWIND_END_PROLOGUE
    mov     QUIC_BL_SIZE(%rdi), %rax
    sub     $QUIC_BL_FIXED, %rax
    sub     QUIC_BL_COUNT(%rdi), %rax
    xor     %ecx, %ecx
    sub     (%rsi), %rax
    cmovb   %rcx, %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_room

/* quic_wake_at(time, wake) -> status: keep the earlier deadline. A leaf. */
LOCAL_FUNCTION quic_wake_at
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rdx
    cmp     (%rsi), %rdx
    jae     1f
    mov     %rdx, (%rsi)
1:  xor     %eax, %eax
    ret
END_FUNCTION quic_wake_at

/* ---------------------------------------------------------------- Slots and handles */

/*
 * Look up the handle in a read-only state table. The four scalar inputs
 * and the slot-offset result are pointers to u64 words. The result is
 * the state-relative slot offset when live and generation-matched, or 0.
 */
LOCAL_FUNCTION quic_slot
    UNWIND_END_PROLOGUE
    mov     (%rcx), %rcx
    mov     %ecx, %eax
    cmp     (%rsi), %rax
    jae     8f
    imul    (%rdx), %rax
    add     (%rdi), %rax
    lea     (%r8,%rax), %r10
    shr     $32, %rcx
    cmp     %ecx, (%r10)
    jne     8f
    cmpl    $0, 4(%r10)
    jne     9f
8:  xor     %eax, %eax
9:  mov     %rax, (%r9)
    xor     %eax, %eax
    ret
END_FUNCTION quic_slot

/* Adapt the local handle lookup callers to the explicit buffer ABI. */
.macro SLOT_LOOKUP table, count, stride
    sub     $(24), %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    movq    $\stride, 8(%rsp)
    lea     \table(%r15), %rdi
    lea     \count(%r15), %rsi
    lea     8(%rsp), %rdx
    mov     %rsp, %rcx
    mov     %r15, %r8
    lea     16(%rsp), %r9
    call    quic_slot
    mov     16(%rsp), %rax
    test    %rax, %rax
    jz      1f
    add     %r15, %rax
1:  UNWIND_BEGIN_EPILOGUE
    add     $(24), %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
.endm

/* quic_conn(handle) -> the connection slot, or 0. */
LOCAL_FUNCTION quic_conn
    SLOT_LOOKUP ST_CONN_OFF, ST_CONN_COUNT, C_SIZE
END_FUNCTION quic_conn

/* quic_stream(handle) -> the stream slot, or 0. */
LOCAL_FUNCTION quic_stream
    SLOT_LOOKUP ST_STREAM_OFF, ST_STREAM_COUNT, S_SIZE
END_FUNCTION quic_stream

/*
 * quic_handle(state, table, stride, slot, handle) -> status.
 * The table and slot are state-relative u64 offsets. Both pinned slot
 * strides admit exact reciprocal scaling over their valid index ranges.
 */
.if C_SIZE != 2520
.error "quic_handle connection reciprocal requires a 2520-byte stride"
.endif
.if S_SIZE != 352
.error "quic_handle stream reciprocal requires a 352-byte stride"
.endif
LOCAL_FUNCTION quic_handle
    UNWIND_END_PROLOGUE
    mov     (%rcx), %rax
    mov     %rax, %r9
    sub     (%rsi), %rax
    add     %rdi, %r9
    movl    (%r9), %r9d
    cmpq    $S_SIZE, (%rdx)
    je      1f
    imul    $106523, %rax, %rax
    jmp     2f
1:  imul    $762601, %rax, %rax
2:  shr     $28, %rax
    shl     $32, %r9
    or      %r9, %rax
    mov     %rax, (%r8)
    xor     %eax, %eax
    ret
END_FUNCTION quic_handle

/*
 * quic_alloc_slot(table field, count field, stride) -> a free slot, zeroed
 * after its generation, with the generation one higher and the in-use word
 * set to 1; 0 when every slot is in use.
 */
LOCAL_FUNCTION quic_alloc_slot
    ENTER   ZERO_LOCALS
    mov     (%r15,%rdi), %rbx
    add     %r15, %rbx
    mov     (%r15,%rsi), %rbp
    mov     %rdx, %r12
1:  test    %rbp, %rbp
    jz      8f
    cmpl    $0, 4(%rbx)
    je      2f
    add     %r12, %rbx
    dec     %rbp
    jmp     1b
2:  movl    (%rbx), %r13d
    lea     8(%rbx), %rdi
    lea     -8(%r12), %rsi
    ZERO_BYTES 0
    inc     %r13d
    movl    %r13d, (%rbx)
    movl    $1, 4(%rbx)
    mov     %rbx, %rax
    jmp     9f
8:  xor     %eax, %eax
9:  LEAVE   ZERO_LOCALS
END_FUNCTION quic_alloc_slot

/* Write the connection handle from the state and slot pointers. The
 * 2520-byte connection stride uses the reciprocal checked in quic_handle.
 */
LOCAL_FUNCTION quic_conn_handle
    UNWIND_END_PROLOGUE
    mov     %rsi, %rax
    sub     %rdi, %rax
    sub     ST_CONN_OFF(%rdi), %rax
    movl    (%rsi), %r9d
    imul    $106523, %rax, %rax
    shr     $28, %rax
    shl     $32, %r9
    or      %r9, %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_conn_handle
/* Preserve the relative location of the verified following leaf. */
    .space  48

/* quic_stream_handle(state, stream, handle) -> status. */
LOCAL_FUNCTION quic_stream_handle
    sub     $24, %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    sub     %rdi, %rsi
    mov     %rsi, 0(%rsp)
    movq    $S_SIZE, 8(%rsp)
    mov     %rdx, %r8
    lea     ST_STREAM_OFF(%rdi), %rsi
    lea     8(%rsp), %rdx
    mov     %rsp, %rcx
    call    quic_handle
    UNWIND_BEGIN_EPILOGUE
    add     $24, %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_handle
/* Preserve the linked distance from quic_bytes_is to quic_equal. */
    .space  33

/* Map a connection slot offset to its index in the connection table.
 * All three operands are pointers to u64 words. On valid slots the delta
 * is 2520 * index, where index < 65536. Since 2520 * 106523 = 2^28 + 2504,
 * multiplying by 106523 and shifting right by 28 recovers the index.
 */
.if C_SIZE != 2520
.error "quic_conn_index reciprocal requires a 2520-byte stride"
.endif
LOCAL_FUNCTION quic_conn_index
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    sub     (%rdi), %rax
    imul    $106523, %rax, %rax
    shr     $28, %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_conn_index

/* Map a connection table offset and index to a state-relative slot offset.
 * All three operands are pointers to u64 words.
 */
LOCAL_FUNCTION quic_conn_at
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    imul    $C_SIZE, %rax, %rax
    add     (%rdi), %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_conn_at

/* quic_stream_at(table_offset, index, slot_offset): map a valid table
 * index to the state-relative byte offset of its slot. All words are u64.
 */
.if S_SIZE != 352
.error "quic_stream_at scaling must match the slot stride"
.endif
LOCAL_FUNCTION quic_stream_at
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    lea     (%rax,%rax,4), %rcx
    lea     (%rax,%rcx,2), %rax
    shl     $5, %rax
    add     (%rdi), %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_stream_at

/* Map a stream slot offset to its index in the stream table.
 * All three operands are pointers to u64 words. For a valid slot the delta
 * is 352 * index, with index < 2^20. Since 352 * 762601 = 2^28 + 96,
 * multiplying by 762601 and shifting right by 28 recovers the index.
 */
.if S_SIZE != 352
.error "quic_stream_index reciprocal requires a 352-byte stride"
.endif
LOCAL_FUNCTION quic_stream_index
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    sub     (%rdi), %rax
    imul    $762601, %rax, %rax
    shr     $28, %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_stream_index

/* ---------------------------------------------------------------- Variable-length integers */

/* quic_vlen(v, bytes): read a u64 below 2^62, write its shortest varint width, return status 0. */
LOCAL_FUNCTION quic_vlen
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rdx
    mov     $1, %eax
    cmp     $64, %rdx
    jb      9f
    mov     $2, %eax
    cmp     $16384, %rdx
    jb      9f
    mov     $4, %eax
    cmp     $(1 << 30), %rdx
    jb      9f
    mov     $8, %eax
9:  mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION quic_vlen

/* quic_vput(value, available, out) -> status; out holds the width and wire bytes. */
LOCAL_FUNCTION quic_vput
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     $1, %ecx
    cmp     $64, %rax
    jb      1f
    mov     $2, %ecx
    cmp     $16384, %rax
    jb      2f
    mov     $4, %ecx
    cmp     $(1 << 30), %rax
    jb      4f
    mov     $8, %ecx
    movabs  $0xC000000000000000, %r8
    or      %r8, %rax
    jmp     1f
4:  or      $0x80000000, %eax
    jmp     1f
2:  or      $0x4000, %eax
1:  cmp     (%rsi), %rcx
    ja      8f
    mov     %rcx, (%rdx)
3:  sub     $1, %rcx
    movb    %al, 8(%rdx,%rcx)
    shr     $8, %rax
    test    %rcx, %rcx
    jne     3b
    xor     %eax, %eax
    ret
8:  mov     $QUIC_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION quic_vput

/* Pass aligned, disjoint slots to the encoder. The caller reserves the wire extent. */
.macro QUIC_VPUT_WIRE off
    mov     %rsi, (\off + 0)(%rsp)
    movq    $8, (\off + 8)(%rsp)
    mov     %rdi, (\off + 32)(%rsp)
    lea     (\off + 0)(%rsp), %rdi
    lea     (\off + 8)(%rsp), %rsi
    lea     (\off + 16)(%rsp), %rdx
    call    quic_vput
    test    %eax, %eax
    jz      97f
    ud2
97:
    mov     (\off + 32)(%rsp), %rdi
    lea     (\off + 24)(%rsp), %rsi
    mov     (\off + 16)(%rsp), %rdx
    MOVE_BYTES_FORWARD
.endm

/* quic_vput2(value, out) -> status: value below 16384, two-byte varint. */
LOCAL_FUNCTION quic_vput2
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rcx
    mov     %ecx, %eax
    shr     $8, %eax
    or      $0x40, %eax
    movb    %al, (%rsi)
    movb    %cl, 1(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION quic_vput2

/* quic_vget(wire, available, out) -> status; out holds width and value. */
LOCAL_FUNCTION quic_vget
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    test    %rax, %rax
    jz      8f
    movzbl  (%rdi), %ecx
    mov     %ecx, %r9d
    shr     $6, %ecx
    mov     $1, %r8d
    shl     %cl, %r8
    cmp     %r8, %rax
    jb      8f
    mov     %r8, (%rdx)
    and     $0x3F, %r9d
    mov     $1, %eax
1:  cmp     %r8, %rax
    jae     2f
    shl     $8, %r9
    movzbl  (%rdi,%rax), %ecx
    or      %rcx, %r9
    inc     %rax
    jmp     1b
2:  mov     %r9, 8(%rdx)
    xor     %eax, %eax
    ret
8:  mov     $2, %eax
    ret
END_FUNCTION quic_vget

/*
 * Stage min(end - cursor, 8) bytes in aligned caller slots, then adapt the
 * decoder result to the enclosing parser's cursor and value registers.
 * Copy length depends only on the supplied extent; decoding uses the wire tag.
 */
.set VGET_FRAME, 48
.macro QUIC_VGET_WIRE off
    cmp     %rsi, %rdi
    jae     96f
    mov     %rdi, (\off + 32)(%rsp)
    mov     %rsi, (\off + 40)(%rsp)
    mov     %rsi, %r8
    sub     %rdi, %r8
    mov     $(8), %ecx
    cmp     %rcx, %r8
    cmova   %rcx, %r8
    mov     %r8, (\off + 8)(%rsp)
    xor     %r9d, %r9d
97: movb    (%rdi,%r9), %al
    movb    %al, \off(%rsp,%r9)
    inc     %r9
    cmp     %r8, %r9
    jb      97b
    lea     \off(%rsp), %rdi
    lea     (\off + 8)(%rsp), %rsi
    lea     (\off + 16)(%rsp), %rdx
    call    quic_vget
    mov     (\off + 32)(%rsp), %rdi
    mov     (\off + 40)(%rsp), %rsi
    test    %rax, %rax
    jnz     96f
    mov     (\off + 16)(%rsp), %rax
    add     %rdi, %rax
    mov     (\off + 24)(%rsp), %rdx
    jmp     98f
96: xor     %eax, %eax
    xor     %edx, %edx
98:
.endm

/* quic_put16(v, out) -> status: low 16 bits in big endian. A leaf. */
LOCAL_FUNCTION quic_put16
    UNWIND_END_PROLOGUE
    mov     (%rdi), %ecx
    rol     $8, %cx
    movw    %cx, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION quic_put16

/* quic_put24(value, out) -> status: low 24 bits in network order. */
LOCAL_FUNCTION quic_put24
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rcx
    mov     %ecx, %eax
    shr     $16, %eax
    movb    %al, (%rsi)
    mov     %ecx, %eax
    shr     $8, %eax
    movb    %al, 1(%rsi)
    movb    %cl, 2(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION quic_put24

/* quic_get24(p, out) -> status; writes the big-endian value as a u64. */
LOCAL_FUNCTION quic_get24
    UNWIND_END_PROLOGUE
    movzbl  (%rdi), %eax
    shl     $16, %eax
    movzbl  1(%rdi), %ecx
    shl     $8, %ecx
    or      %ecx, %eax
    movzbl  2(%rdi), %ecx
    or      %ecx, %eax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION quic_get24

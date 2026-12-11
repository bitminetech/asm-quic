/*
 * Helpers of the core: the state heap, random bytes, actions, slots and
 * handles, and the variable-length integers of QUIC (RFC 9000 section 16).
 * x27 holds the state and x28 the scratch of the step.
 */

/* ---------------------------------------------------------------- Heap */

/*
 * quic_heap_alloc(n) -> the state offset of a block of at least n bytes, or 0
 * when the heap cannot hold it. A buddy allocator over the heap of the state:
 * a block of order k is 2^k bytes, its first HB_HEADER bytes the header. A leaf.
 * x8 heap base, x9 order wanted, x10 top order, x11 order tried, x12 block, x13 lists.
 */
LOCAL_FUNCTION quic_heap_alloc
    UNWIND_END_PROLOGUE
    ldr     x8, [x27, #ST_HEAP_OFF]
    add     x8, x27, x8
    ldr     x10, [x27, #ST_HEAP_SIZE]
    rbit    x10, x10
    clz     x10, x10
    add     x0, x0, #HB_HEADER
    sub     x1, x0, #1
    clz     x1, x1
    mov     x9, #64
    sub     x9, x9, x1
    cmp     x9, #HEAP_MIN_ORDER
    mov     x1, #HEAP_MIN_ORDER
    csel    x9, x1, x9, lo
    mov     x0, #0
    cmp     x9, x10
    b.hi    9f
    mov     x11, x9
    add     x13, x27, #ST_HEAP_FREE
1:  cmp     x11, x10
    b.hi    9f
    ldr     x12, [x13, x11, lsl #3]
    cmn     x12, #1
    b.ne    2f
    add     x11, x11, #1
    b       1b
2:  add     x14, x8, x12
    ldr     x15, [x14, #HB_NEXT]
    str     x15, [x13, x11, lsl #3]
    cmn     x15, #1
    b.eq    3f
    add     x16, x8, x15
    mov     x17, #NONE
    str     x17, [x16, #HB_PREV]
3:  cmp     x11, x9
    b.ls    4f
    sub     x11, x11, #1
    mov     x15, #1
    lsl     x15, x15, x11
    add     x15, x12, x15
    add     x16, x8, x15
    str     w11, [x16, #HB_ORDER]
    mov     w17, #1
    str     w17, [x16, #HB_FREE]
    ldr     x17, [x13, x11, lsl #3]
    str     x17, [x16, #HB_NEXT]
    mov     x1, #NONE
    str     x1, [x16, #HB_PREV]
    cmn     x17, #1
    b.eq    31f
    add     x1, x8, x17
    str     x15, [x1, #HB_PREV]
31: str     x15, [x13, x11, lsl #3]
    b       3b
4:  str     w9, [x14, #HB_ORDER]
    str     wzr, [x14, #HB_FREE]
    mov     x15, #1
    lsl     x15, x15, x9
    ldr     x16, [x27, #ST_HEAP_USED]
    add     x16, x16, x15
    str     x16, [x27, #ST_HEAP_USED]
    sub     x0, x14, x27
    add     x0, x0, #HB_HEADER
9:  ret
END_FUNCTION quic_heap_alloc

/*
 * quic_heap_free(offset): returns a block of quic_heap_alloc, joining it with
 * its free buddies. Offset 0 does nothing. A leaf.
 */
LOCAL_FUNCTION quic_heap_free
    UNWIND_END_PROLOGUE
    cbz     x0, 9f
    ldr     x8, [x27, #ST_HEAP_OFF]
    sub     x12, x0, x8
    sub     x12, x12, #HB_HEADER
    add     x8, x27, x8
    ldr     x10, [x27, #ST_HEAP_SIZE]
    rbit    x10, x10
    clz     x10, x10
    add     x13, x27, #ST_HEAP_FREE
    add     x14, x8, x12
    ldr     w9, [x14, #HB_ORDER]
    mov     x15, #1
    lsl     x15, x15, x9
    ldr     x16, [x27, #ST_HEAP_USED]
    sub     x16, x16, x15
    str     x16, [x27, #ST_HEAP_USED]
1:  cmp     x9, x10
    b.hs    3f
    mov     x15, #1
    lsl     x15, x15, x9
    eor     x15, x12, x15
    add     x16, x8, x15
    ldr     w17, [x16, #HB_FREE]
    cbz     w17, 3f
    ldr     w17, [x16, #HB_ORDER]
    cmp     x17, x9
    b.ne    3f
    ldr     x1, [x16, #HB_NEXT]
    ldr     x2, [x16, #HB_PREV]
    cmn     x2, #1
    b.eq    11f
    add     x3, x8, x2
    str     x1, [x3, #HB_NEXT]
    b       12f
11: str     x1, [x13, x9, lsl #3]
12: cmn     x1, #1
    b.eq    13f
    add     x3, x8, x1
    str     x2, [x3, #HB_PREV]
13: str     wzr, [x16, #HB_FREE]
    cmp     x15, x12
    csel    x12, x15, x12, lo
    add     x9, x9, #1
    b       1b
3:  add     x14, x8, x12
    str     w9, [x14, #HB_ORDER]
    mov     w17, #1
    str     w17, [x14, #HB_FREE]
    ldr     x17, [x13, x9, lsl #3]
    str     x17, [x14, #HB_NEXT]
    mov     x1, #NONE
    str     x1, [x14, #HB_PREV]
    cmn     x17, #1
    b.eq    4f
    add     x1, x8, x17
    str     x12, [x1, #HB_PREV]
4:  str     x12, [x13, x9, lsl #3]
9:  ret
END_FUNCTION quic_heap_free

/* quic_heap_room(order, room) -> status. Order is u32, room is u64. */
LOCAL_FUNCTION quic_heap_room
    UNWIND_END_PROLOGUE
    ldr     w2, [x0]
    mov     x3, #1
    lsl     x3, x3, x2
    sub     x3, x3, #HB_HEADER
    str     x3, [x1]
    mov     x0, #0
    ret
END_FUNCTION quic_heap_room

/* ---------------------------------------------------------------- Random bytes */

/*
 * quic_random(dst, n): n bytes from the DRBG: SHA-256(key || counter) for each
 * 32 bytes, the counter one higher each time.
 */
LOCAL_FUNCTION quic_random
    ENTER   COPY_LOCALS, 96
    mov     x20, x0
    mov     x21, x1
1:  cbz     x21, 9f
    mov     x9, #64
    str     x9, [sp]
    mov     x9, #QUIC_BL_FIXED
    str     x9, [sp, #8]
    mov     x9, #40
    str     x9, [sp, #16]
    ldp     x9, x10, [x27, #ST_DRBG_KEY]
    stp     x9, x10, [sp, #24]
    ldp     x9, x10, [x27, #ST_DRBG_KEY + 16]
    stp     x9, x10, [sp, #40]
    ldr     x9, [x27, #ST_DRBG_COUNT]
    str     x9, [sp, #56]
    add     x9, x9, #1
    str     x9, [x27, #ST_DRBG_COUNT]
    mov     x0, sp
    add     x1, sp, #64
    CALL_GLOBAL crypto_sha256
    mov     x2, #32
    cmp     x21, x2
    csel    x2, x21, x2, lo
    sub     x21, x21, x2
    mov     x0, x20
    add     x1, sp, #64
    COPY_BYTES 0, 96
    mov     x20, x0
    b       1b
9:  LEAVE   COPY_LOCALS, 96
END_FUNCTION quic_random

/* quic_reseed(entropy): the DRBG key becomes SHA-256(key || the 32 entropy bytes). */
LOCAL_FUNCTION quic_reseed
    ENTER   0, 96
    mov     x9, #88
    str     x9, [sp]
    mov     x9, #QUIC_BL_FIXED
    str     x9, [sp, #8]
    mov     x9, #64
    str     x9, [sp, #16]
    ldp     x9, x10, [x27, #ST_DRBG_KEY]
    stp     x9, x10, [sp, #24]
    ldp     x9, x10, [x27, #ST_DRBG_KEY + 16]
    stp     x9, x10, [sp, #40]
    ldp     x9, x10, [x0]
    stp     x9, x10, [sp, #56]
    ldp     x9, x10, [x0, #16]
    stp     x9, x10, [sp, #72]
    mov     x0, sp
    add     x1, x27, #ST_DRBG_KEY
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
    mov     x19, x0
    mov     x20, x1
    ldr     x21, [x28, #SC_ACTIONS]
    ldr     x9, [x21, #QUIC_BL_COUNT]
    ldr     x10, [x21, #QUIC_BL_SIZE]
    sub     x10, x10, #QUIC_BL_FIXED
    sub     x10, x10, x9
    mov     x0, #0
    cmp     x10, x20
    b.lo    9f
    add     x22, x21, #QUIC_BL_FIXED
    add     x22, x22, x9
    add     x9, x9, x20
    str     x9, [x21, #QUIC_BL_COUNT]
    mov     x0, x22
    mov     x1, x20
    ZERO_BYTES 0
    str     x20, [x22, #QUIC_ACT_SIZE]
    str     x19, [x22, #QUIC_ACT_KIND]
    mov     x0, x22
9:  LEAVE   ZERO_LOCALS
END_FUNCTION quic_action

/* quic_room(actions, reserve, result) -> status. A leaf. */
LOCAL_FUNCTION quic_room
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #QUIC_BL_SIZE]
    sub     x3, x3, #QUIC_BL_FIXED
    ldr     x4, [x0, #QUIC_BL_COUNT]
    sub     x3, x3, x4
    ldr     x4, [x1]
    subs    x3, x3, x4
    csel    x3, xzr, x3, lo
    str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION quic_room

/* quic_wake_at(time, wake) -> status: keep the earlier deadline. A leaf. */
LOCAL_FUNCTION quic_wake_at
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x1]
    cmp     x9, x10
    b.hs    1f
    str     x9, [x1]
1:  mov     x0, #QUIC_OK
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
    ldr     x3, [x3]
    ldr     x6, [x1]
    mov     w7, w3
    cmp     x7, x6
    b.hs    8f
    ldr     x6, [x2]
    mul     x7, x7, x6
    ldr     x6, [x0]
    add     x7, x7, x6
    add     x6, x4, x7
    ldr     w8, [x6]
    cmp     x8, x3, lsr #32
    b.ne    8f
    ldr     w8, [x6, #4]
    cbnz    w8, 9f
8:  mov     x7, #0
9:  str     x7, [x5]
    mov     x0, #0
    ret
END_FUNCTION quic_slot

/* Adapt the local handle lookup callers to the explicit buffer ABI. */
.macro SLOT_LOOKUP table, count, stride
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    mov     x6, #\stride
    stp     x0, x6, [sp, #16]
    add     x0, x27, #\table
    add     x1, x27, #\count
    add     x2, sp, #24
    add     x3, sp, #16
    mov     x4, x27
    add     x5, sp, #32
    bl      quic_slot
    ldr     x0, [sp, #32]
    cbz     x0, 1f
    add     x0, x27, x0
1:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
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
    ldr     x5, [x3]
    ldr     x6, [x1]
    sub     x6, x5, x6
    add     x5, x0, x5
    ldr     w5, [x5]
    ldr     x7, [x2]
    cmp     x7, #S_SIZE
    b.eq    1f
    movz    x8, #0xa01b
    movk    x8, #1, lsl #16
    b       2f
1:  movz    x8, #0xa2e9
    movk    x8, #11, lsl #16
2:  mul     x6, x6, x8
    lsr     x6, x6, #28
    lsl     x5, x5, #32
    orr     x6, x6, x5
    str     x6, [x4]
    mov     x0, #0
    ret
END_FUNCTION quic_handle

/* Write the connection handle from the state and slot pointers. The
 * 2520-byte connection stride uses the reciprocal checked in quic_handle.
 */
LOCAL_FUNCTION quic_conn_handle
    UNWIND_END_PROLOGUE
    ldr     x6, [x0, #ST_CONN_OFF]
    sub     x7, x1, x0
    sub     x6, x7, x6
    ldr     w5, [x1]
    movz    x8, #0xa01b
    movk    x8, #1, lsl #16
    mul     x6, x6, x8
    lsr     x6, x6, #28
    lsl     x5, x5, #32
    orr     x6, x6, x5
    str     x6, [x2]
    mov     x0, #0
    ret
END_FUNCTION quic_conn_handle
/* Preserve the relative location of the verified following leaf. */
    .space  48

/* quic_stream_handle(state, stream, handle) -> status. */
LOCAL_FUNCTION quic_stream_handle
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    sub     x9, x1, x0
    str     x9, [sp, #16]
    mov     x9, #S_SIZE
    str     x9, [sp, #24]
    mov     x4, x2
    add     x1, x0, #ST_STREAM_OFF
    add     x2, sp, #24
    add     x3, sp, #16
    bl      quic_handle
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_stream_handle
/* Preserve the linked distance from quic_bytes_is to quic_equal. */
    .space  48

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
    ldr     x3, [x1]
    ldr     x4, [x0]
    sub     x3, x3, x4
    movz    x5, #0xa01b
    movk    x5, #1, lsl #16
    mul     x3, x3, x5
    lsr     x3, x3, #28
    str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION quic_conn_index

/* Map a connection table offset and index to a state-relative slot offset.
 * All three operands are pointers to u64 words.
 */
LOCAL_FUNCTION quic_conn_at
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    ldr     x4, [x0]
    mov     x5, #C_SIZE
    mul     x3, x3, x5
    add     x3, x3, x4
    str     x3, [x2]
    mov     x0, #0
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
    ldr     x3, [x1]
    ldr     x4, [x0]
    add     x5, x3, x3, lsl #2
    add     x3, x3, x5, lsl #1
    add     x3, x4, x3, lsl #5
    str     x3, [x2]
    mov     x0, #0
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
    ldr     x3, [x1]
    ldr     x4, [x0]
    sub     x3, x3, x4
    movz    x5, #0xa2e9
    movk    x5, #11, lsl #16
    mul     x3, x3, x5
    lsr     x3, x3, #28
    str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION quic_stream_index

/*
 * quic_alloc_slot(table field, count field, stride) -> a free slot, zeroed
 * after its generation, with the generation one higher and the in-use word
 * set to 1; 0 when every slot is in use.
 */
LOCAL_FUNCTION quic_alloc_slot
    ENTER   ZERO_LOCALS
    ldr     x19, [x27, x0]
    add     x19, x27, x19
    ldr     x20, [x27, x1]
    mov     x21, x2
1:  cbz     x20, 8f
    ldr     w9, [x19, #4]
    cbz     w9, 2f
    add     x19, x19, x21
    sub     x20, x20, #1
    b       1b
2:  ldr     w22, [x19]
    add     x0, x19, #8
    sub     x1, x21, #8
    ZERO_BYTES 0
    add     w22, w22, #1
    str     w22, [x19]
    mov     w9, #1
    str     w9, [x19, #4]
    mov     x0, x19
    b       9f
8:  mov     x0, #0
9:  LEAVE   ZERO_LOCALS
END_FUNCTION quic_alloc_slot

/* ---------------------------------------------------------------- Variable-length integers */

/* quic_vlen(v, bytes): read a u64 below 2^62, write its shortest varint width, return status 0. */
LOCAL_FUNCTION quic_vlen
    UNWIND_END_PROLOGUE
    ldr     x2, [x0]
    cmp     x2, #64
    b.lo    1f
    mov     x3, #16384
    cmp     x2, x3
    b.lo    2f
    mov     x3, #(1 << 30)
    cmp     x2, x3
    b.lo    4f
    mov     x2, #8
    b       9f
1:  mov     x2, #1
    b       9f
2:  mov     x2, #2
    b       9f
4:  mov     x2, #4
9:  str     x2, [x1]
    mov     x0, #0
    ret
END_FUNCTION quic_vlen

/* quic_vput(value, available, out) -> status; out holds the width and wire bytes. */
LOCAL_FUNCTION quic_vput
    UNWIND_END_PROLOGUE
    ldr     x3, [x0]
    mov     x4, #1
    cmp     x3, #64
    b.lo    1f
    mov     x4, #2
    cmp     x3, #16384
    b.lo    2f
    mov     x4, #4
    mov     x5, #(1 << 30)
    cmp     x3, x5
    b.lo    4f
    mov     x4, #8
    orr     x3, x3, #0xC000000000000000
    b       1f
4:  orr     x3, x3, #0x80000000
    b       1f
2:  orr     x3, x3, #0x4000
1:  ldr     x5, [x1]
    cmp     x5, x4
    b.lo    8f
    str     x4, [x2]
    add     x5, x2, #8
    add     x5, x5, x4
3:  sub     x5, x5, #1
    strb    w3, [x5]
    lsr     x3, x3, #8
    subs    x4, x4, #1
    b.ne    3b
    mov     x0, #0
    ret
8:  mov     x0, #QUIC_BUFFER_TOO_SMALL
    ret
END_FUNCTION quic_vput

/* Pass aligned, disjoint slots to the encoder. The caller reserves the wire extent. */
.macro QUIC_VPUT_WIRE off
    str     x1, [sp, #(\off + 0)]
    mov     x2, #8
    str     x2, [sp, #(\off + 8)]
    str     x0, [sp, #(\off + 32)]
    add     x0, sp, #(\off + 0)
    add     x1, sp, #(\off + 8)
    add     x2, sp, #(\off + 16)
    bl      quic_vput
    cbz     x0, 97f
    brk     #0
97:
    ldr     x0, [sp, #(\off + 32)]
    add     x1, sp, #(\off + 24)
    ldr     x2, [sp, #(\off + 16)]
    add     x3, x0, x2
98:
    ldrb    w4, [x1], #1
    strb    w4, [x0], #1
    cmp     x0, x3
    b.ne    98b
.endm

/* quic_vput2(value, out) -> status: value below 16384, two-byte varint. */
LOCAL_FUNCTION quic_vput2
    UNWIND_END_PROLOGUE
    ldr     x2, [x0]
    lsr     x3, x2, #8
    orr     w3, w3, #0x40
    strb    w3, [x1]
    strb    w2, [x1, #1]
    mov     x0, #0
    ret
END_FUNCTION quic_vput2

/* quic_vget(wire, available, out) -> status; out holds width and value. */
LOCAL_FUNCTION quic_vget
    UNWIND_END_PROLOGUE
    ldr     x5, [x1]
    cbz     x5, 8f
    ldrb    w3, [x0]
    lsr     x6, x3, #6
    mov     x4, #1
    lsl     x4, x4, x6
    cmp     x5, x4
    b.lo    8f
    str     x4, [x2]
    and     x6, x3, #0x3F
    mov     x7, #1
1:  cmp     x7, x4
    b.hs    2f
    ldrb    w3, [x0, x7]
    orr     x6, x3, x6, lsl #8
    add     x7, x7, #1
    b       1b
2:  str     x6, [x2, #8]
    mov     x0, #0
    ret
8:  mov     x0, #2
    ret
END_FUNCTION quic_vget

/*
 * Stage min(end - cursor, 8) bytes in aligned caller slots, then adapt the
 * decoder result to the enclosing parser's cursor and value registers.
 * Copy length depends only on the supplied extent; decoding uses the wire tag.
 */
.set VGET_FRAME, 48
.macro QUIC_VGET_WIRE off
    cmp     x0, x1
    b.hs    96f
    str     x0, [sp, #(\off + 32)]
    sub     x3, x1, x0
    cmp     x3, #8
    mov     x4, #8
    csel    x3, x3, x4, ls
    str     x3, [sp, #(\off + 8)]
    add     x4, sp, #\off
    mov     x5, #0
97: ldrb    w6, [x0, x5]
    strb    w6, [x4, x5]
    add     x5, x5, #1
    cmp     x5, x3
    b.lo    97b
    mov     x0, x4
    add     x1, x4, #8
    add     x2, x4, #16
    bl      quic_vget
    cbnz    x0, 96f
    ldp     x2, x1, [sp, #(\off + 16)]
    ldr     x0, [sp, #(\off + 32)]
    add     x0, x0, x2
    b       98f
96: mov     x0, #0
    mov     x1, #0
98:
.endm

/* quic_put16(v, out) -> status: low 16 bits in big endian. A leaf. */
LOCAL_FUNCTION quic_put16
    UNWIND_END_PROLOGUE
    ldr     w2, [x0]
    lsr     w2, w2, #8
    strb    w2, [x1]
    ldrb    w2, [x0]
    strb    w2, [x1, #1]
    mov     x0, #0
    ret
END_FUNCTION quic_put16

/* quic_put24(value, out) -> status: low 24 bits in network order. */
LOCAL_FUNCTION quic_put24
    UNWIND_END_PROLOGUE
    ldr     w2, [x0]
    lsr     w3, w2, #16
    strb    w3, [x1]
    lsr     w3, w2, #8
    strb    w3, [x1, #1]
    strb    w2, [x1, #2]
    mov     x0, #0
    ret
END_FUNCTION quic_put24

/* quic_get24(p, out) -> status; writes the big-endian value as a u64. */
LOCAL_FUNCTION quic_get24
    UNWIND_END_PROLOGUE
    ldrb    w4, [x0]
    ldrb    w2, [x0, #1]
    ldrb    w3, [x0, #2]
    lsl     w4, w4, #16
    orr     w4, w4, w2, lsl #8
    orr     w4, w4, w3
    str     x4, [x1]
    mov     x0, #0
    ret
END_FUNCTION quic_get24

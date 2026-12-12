/*
 * Helpers of the core: the state heap, random bytes, actions, slots and
 * handles, and the variable-length integers of QUIC (RFC 9000 section 16).
 * s9 holds the state and s10 the scratch of the step.
 */

/*
 * quic_heap_alloc(n) -> the state offset of n usable bytes, or 0 when no
 * block is free. Blocks are 2^order bytes with a 16-byte header; free
 * blocks sit on one doubly linked list for each order. A leaf.
 * a7 heap base, t0 order, t1 top order, t2 order found, t3 block, t4
 * lists, t5 the block's address, t6 a6 a5 a1 temporaries.
 */
LOCAL_FUNCTION quic_heap_alloc
    UNWIND_END_PROLOGUE
    ld      a7, ST_HEAP_OFF(s9)
    add     a7, s9, a7
    ld      t6, ST_HEAP_SIZE(s9)            # the top order: the size is a power of 2
    li      t1, 0
1:  andi    a6, t6, 1
    bnez    a6, 2f
    srli    t6, t6, 1
    addi    t1, t1, 1
    j       1b
2:  addi    t6, a0, (HB_HEADER - 1)         # the order that holds n + 16: the bit length of n + 15
    li      t0, 0
3:  beqz    t6, 4f
    srli    t6, t6, 1
    addi    t0, t0, 1
    j       3b
4:  li      a6, HEAP_MIN_ORDER
    bgeu    t0, a6, 5f
    mv      t0, a6
5:  li      a0, 0
    bltu    t1, t0, 9f
    mv      t2, t0
    addi    t4, s9, ST_HEAP_FREE
6:  bltu    t1, t2, 9f
    slli    a6, t2, 3
    add     a6, t4, a6
    ld      t3, 0(a6)
    li      a5, NONE
    bne     t3, a5, 7f
    addi    t2, t2, 1
    j       6b
7:  add     t5, a7, t3                      # take the block off its list
    ld      t6, HB_NEXT(t5)
    sd      t6, 0(a6)
    beq     t6, a5, 8f
    add     a6, a7, t6
    sd      a5, HB_PREV(a6)
8:  bgeu    t0, t2, 10f                     # split down to the order asked for
    addi    t2, t2, -1
    li      t6, 1
    sll     t6, t6, t2
    add     t6, t3, t6                      # the upper half becomes free
    add     a6, a7, t6
    sw      t2, HB_ORDER(a6)
    li      a5, 1
    sw      a5, HB_FREE(a6)
    slli    a1, t2, 3
    add     a1, t4, a1
    ld      a5, 0(a1)
    sd      a5, HB_NEXT(a6)
    li      a0, NONE
    sd      a0, HB_PREV(a6)
    beq     a5, a0, 81f
    add     a5, a7, a5
    sd      t6, HB_PREV(a5)
81: sd      t6, 0(a1)
    j       8b
10: sw      t0, HB_ORDER(t5)
    sw      zero, HB_FREE(t5)
    li      t6, 1
    sll     t6, t6, t0
    ld      a6, ST_HEAP_USED(s9)
    add     a6, a6, t6
    sd      a6, ST_HEAP_USED(s9)
    sub     a0, t5, s9
    addi    a0, a0, HB_HEADER
9:  ret
END_FUNCTION quic_heap_alloc

/*
 * quic_heap_free(offset): returns a block from quic_heap_alloc, joining it with
 * its free buddies. Offset 0 does nothing. A leaf.
 * a7 heap base, t0 order, t1 top order, t3 block, t4 lists, t5 address,
 * t6 buddy, a6 its address.
 */
LOCAL_FUNCTION quic_heap_free
    UNWIND_END_PROLOGUE
    beqz    a0, 9f
    ld      a7, ST_HEAP_OFF(s9)
    sub     t3, a0, a7
    addi    t3, t3, -HB_HEADER
    add     a7, s9, a7
    ld      t6, ST_HEAP_SIZE(s9)
    li      t1, 0
1:  andi    a6, t6, 1
    bnez    a6, 2f
    srli    t6, t6, 1
    addi    t1, t1, 1
    j       1b
2:  addi    t4, s9, ST_HEAP_FREE
    add     t5, a7, t3
    lwu     t0, HB_ORDER(t5)
    li      t6, 1
    sll     t6, t6, t0
    ld      a6, ST_HEAP_USED(s9)
    sub     a6, a6, t6
    sd      a6, ST_HEAP_USED(s9)
3:  bgeu    t0, t1, 5f
    li      t6, 1
    sll     t6, t6, t0
    xor     t6, t3, t6                      # the buddy
    add     a6, a7, t6
    lwu     a5, HB_FREE(a6)
    beqz    a5, 5f
    lwu     a5, HB_ORDER(a6)
    bne     a5, t0, 5f
    ld      a1, HB_NEXT(a6)                 # take the buddy off its list
    ld      a2, HB_PREV(a6)
    li      a4, NONE
    beq     a2, a4, 31f
    add     a3, a7, a2
    sd      a1, HB_NEXT(a3)
    j       32f
31: slli    a3, t0, 3
    add     a3, t4, a3
    sd      a1, 0(a3)
32: beq     a1, a4, 33f
    add     a3, a7, a1
    sd      a2, HB_PREV(a3)
33: sw      zero, HB_FREE(a6)
    bgeu    t6, t3, 34f
    mv      t3, t6
34: addi    t0, t0, 1
    j       3b
5:  add     t5, a7, t3                      # push the joined block
    sw      t0, HB_ORDER(t5)
    li      a5, 1
    sw      a5, HB_FREE(t5)
    slli    a3, t0, 3
    add     a3, t4, a3
    ld      a5, 0(a3)
    sd      a5, HB_NEXT(t5)
    li      a1, NONE
    sd      a1, HB_PREV(t5)
    beq     a5, a1, 6f
    add     a1, a7, a5
    sd      t3, HB_PREV(a1)
6:  sd      t3, 0(a3)
9:  ret
END_FUNCTION quic_heap_free

/*
 * quic_random(dst, n): n bytes from the DRBG: SHA-256(key || counter) blocks,
 * the counter going up by one for each block.
 * Extra: sp + FL the ByteList (64 bytes), sp + FL + 64 the block.
 */
LOCAL_FUNCTION quic_random
    ENTER   COPY_LOCALS, 96
    mv      s2, a0
    mv      s3, a1
1:  beqz    s3, 9f
    li      t0, 64
    sd      t0, FL(sp)
    li      t0, QUIC_BL_FIXED
    sd      t0, (FL + 8)(sp)
    li      t0, 40
    sd      t0, (FL + 16)(sp)
    ld      t0, ST_DRBG_KEY(s9)
    sd      t0, (FL + 24)(sp)
    ld      t0, (ST_DRBG_KEY + 8)(s9)
    sd      t0, (FL + 32)(sp)
    ld      t0, (ST_DRBG_KEY + 16)(s9)
    sd      t0, (FL + 40)(sp)
    ld      t0, (ST_DRBG_KEY + 24)(s9)
    sd      t0, (FL + 48)(sp)
    ld      t0, ST_DRBG_COUNT(s9)
    sd      t0, (FL + 56)(sp)
    addi    t0, t0, 1
    sd      t0, ST_DRBG_COUNT(s9)
    addi    a0, sp, FL
    addi    a1, sp, (FL + 64)
    CALL_GLOBAL crypto_sha256
    li      a2, 32
    bgeu    s3, a2, 2f
    mv      a2, s3
2:  sub     s3, s3, a2
    mv      a0, s2
    addi    a1, sp, (FL + 64)
    COPY_BYTES 0, 96
    mv      s2, a0
    j       1b
9:  LEAVE   COPY_LOCALS, 96
END_FUNCTION quic_random

/* quic_reseed(entropy): the DRBG key becomes SHA-256(key || the 32 entropy bytes). */
LOCAL_FUNCTION quic_reseed
    ENTER   0, 96
    li      t0, 88
    sd      t0, FL(sp)
    li      t0, QUIC_BL_FIXED
    sd      t0, (FL + 8)(sp)
    li      t0, 64
    sd      t0, (FL + 16)(sp)
    ld      t0, ST_DRBG_KEY(s9)
    sd      t0, (FL + 24)(sp)
    ld      t0, (ST_DRBG_KEY + 8)(s9)
    sd      t0, (FL + 32)(sp)
    ld      t0, (ST_DRBG_KEY + 16)(s9)
    sd      t0, (FL + 40)(sp)
    ld      t0, (ST_DRBG_KEY + 24)(s9)
    sd      t0, (FL + 48)(sp)
    ld      t0, 0(a0)
    sd      t0, (FL + 56)(sp)
    ld      t0, 8(a0)
    sd      t0, (FL + 64)(sp)
    ld      t0, 16(a0)
    sd      t0, (FL + 72)(sp)
    ld      t0, 24(a0)
    sd      t0, (FL + 80)(sp)
    addi    a0, sp, FL
    addi    a1, s9, ST_DRBG_KEY
    CALL_GLOBAL crypto_sha256
    LEAVE   0, 96
END_FUNCTION quic_reseed

/*
 * quic_action(kind, size) -> the new action, zeroed, with size and kind set;
 * 0 when the action list has no room. size is a multiple of 8.
 */
LOCAL_FUNCTION quic_action
    ENTER   ZERO_LOCALS
    mv      s1, a0
    mv      s2, a1
    ld      s3, SC_ACTIONS(s10)
    ld      t0, QUIC_BL_COUNT(s3)
    ld      t1, QUIC_BL_SIZE(s3)
    addi    t1, t1, -QUIC_BL_FIXED
    sub     t1, t1, t0
    li      a0, 0
    bltu    t1, s2, 9f
    addi    s4, s3, QUIC_BL_FIXED
    add     s4, s4, t0
    add     t0, t0, s2
    sd      t0, QUIC_BL_COUNT(s3)
    mv      a0, s4
    mv      a1, s2
    ZERO_BYTES 0
    sd      s2, QUIC_ACT_SIZE(s4)
    sd      s1, QUIC_ACT_KIND(s4)
    mv      a0, s4
9:  LEAVE   ZERO_LOCALS
END_FUNCTION quic_action

/* quic_room(actions, reserve, result) -> status. A leaf. */
LOCAL_FUNCTION quic_room
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a3, QUIC_BL_SIZE(a0)
    addi    a3, a3, -QUIC_BL_FIXED
    ld      a4, QUIC_BL_COUNT(a0)
    sub     a3, a3, a4
    ld      a4, 0(a1)
    sltu    a5, a3, a4
    sub     a3, a3, a4
    addi    a5, a5, -1
    and     a3, a3, a5
    sd      a3, 0(a2)
    li      a0, 0
    ret
    .option pop
END_FUNCTION quic_room

/* quic_wake_at(time, wake) -> status: keep the earlier deadline. A leaf. */
LOCAL_FUNCTION quic_wake_at
    UNWIND_END_PROLOGUE
    ld      a2, 0(a0)
    ld      a3, 0(a1)
    bgeu    a2, a3, 1f
    sd      a2, 0(a1)
1:  li      a0, QUIC_OK
    ret
END_FUNCTION quic_wake_at

/*
 * Look up the handle in a read-only state table. The four scalar inputs
 * and the slot-offset result are pointers to u64 words. The result is
 * the state-relative slot offset when live and generation-matched, or 0.
 */
LOCAL_FUNCTION quic_slot
    UNWIND_END_PROLOGUE
    ld      a3, 0(a3)
    ld      a6, 0(a1)
    slli    a7, a3, 32
    srli    a7, a7, 32
    bgeu    a7, a6, 8f
    ld      a6, 0(a2)
    mul     a7, a7, a6
    ld      a6, 0(a0)
    add     a7, a7, a6
    add     a6, a4, a7
    lwu     t0, 0(a6)
    srli    a3, a3, 32
    bne     t0, a3, 8f
    lwu     t0, 4(a6)
    bnez    t0, 9f
8:  li      a7, 0
9:  sd      a7, 0(a5)
    li      a0, 0
    ret
END_FUNCTION quic_slot

/* Adapt the local handle lookup callers to the explicit buffer ABI. */
.macro SLOT_LOOKUP table, count, stride
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    li      a6, \stride
    sd      a0, 0(sp)
    sd      a6, 8(sp)
    addi    a0, s9, \table
    addi    a1, s9, \count
    addi    a2, sp, 8
    mv      a3, sp
    mv      a4, s9
    addi    a5, sp, 16
    call    quic_slot
    ld      a0, 16(sp)
    beqz    a0, 1f
    add     a0, s9, a0
1:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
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
    .option push
    .option norvc
    ld      t0, 0(a3)
    ld      t1, 0(a1)
    sub     t1, t0, t1
    add     t0, a0, t0
    lwu     t0, 0(t0)
    ld      t2, 0(a2)
    li      a5, S_SIZE
    beq     t2, a5, 1f
    li      a5, 106523
    j       2f
1:  li      a5, 762601
2:  mul     t1, t1, a5
    srli    t1, t1, 28
    slli    t0, t0, 32
    or      t1, t1, t0
    sd      t1, 0(a4)
    li      a0, 0
    ret
    .option pop
END_FUNCTION quic_handle

/*
 * quic_alloc_slot(table, count, stride, offset) -> status.
 * Select the first free slot and publish its table-relative offset.
 */
LOCAL_FUNCTION quic_alloc_slot
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a1, 0(a1)
    ld      a2, 0(a2)
    mv      t0, a0
1:  beqz    a1, 8f
    lwu     t1, 4(t0)
    beqz    t1, 2f
    add     t0, t0, a2
    addi    a1, a1, -1
    j       1b
2:  lwu     t1, 0(t0)
    addiw   t1, t1, 1
    sw      t1, 0(t0)
    li      t1, 1
    sw      t1, 4(t0)
3:  addi    a2, a2, -8
    add     t1, t0, a2
    sd      zero, 0(t1)
    addi    t1, a2, -8
    bnez    t1, 3b
    sub     t0, t0, a0
    sd      t0, 0(a3)
    li      a0, QUIC_OK
    ret
8:  li      a0, QUIC_BUFFER_TOO_SMALL
    ret
    .option pop
END_FUNCTION quic_alloc_slot


/* quic_heap_room(order, room) -> status. Order is u32, room is u64. */
LOCAL_FUNCTION quic_heap_room
    UNWIND_END_PROLOGUE
    lwu     a2, 0(a0)
    li      a3, 1
    sll     a3, a3, a2
    addi    a3, a3, -HB_HEADER
    sd      a3, 0(a1)
    li      a0, 0
    ret
END_FUNCTION quic_heap_room

/* Write the connection handle from the state and slot pointers. The
 * 2520-byte connection stride uses the reciprocal checked in quic_handle.
 */
LOCAL_FUNCTION quic_conn_handle
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t1, ST_CONN_OFF(a0)
    sub     t2, a1, a0
    sub     t1, t2, t1
    lwu     t0, 0(a1)
    li      a5, 106523
    mul     t1, t1, a5
    srli    t1, t1, 28
    slli    t0, t0, 32
    or      t1, t1, t0
    sd      t1, 0(a2)
    li      a0, 0
    ret
    .option pop
END_FUNCTION quic_conn_handle
/* Preserve the relative location of the verified following leaf. */
    .space  32

/* quic_stream_handle(state, stream, handle) -> status. */
LOCAL_FUNCTION quic_stream_handle
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    sub     t0, a1, a0
    sd      t0, 0(sp)
    li      t0, S_SIZE
    sd      t0, 8(sp)
    mv      a4, a2
    addi    a1, a0, ST_STREAM_OFF
    addi    a2, sp, 8
    mv      a3, sp
    jal     ra, quic_handle
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION quic_stream_handle
/* Preserve the linked distance from quic_bytes_is to quic_equal. */
    .space  36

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
    ld      a3, 0(a1)
    ld      a4, 0(a0)
    sub     a3, a3, a4
    li      a5, 106523
    mul     a3, a3, a5
    srli    a3, a3, 28
    sd      a3, 0(a2)
    li      a0, 0
    ret
END_FUNCTION quic_conn_index

/* Map a connection table offset and index to a state-relative slot offset.
 * All three operands are pointers to u64 words.
 */
.if C_SIZE % 8
.error "quic_conn_at scaling requires an 8-byte stride multiple"
.endif
LOCAL_FUNCTION quic_conn_at
    UNWIND_END_PROLOGUE
    ld      a3, 0(a1)
    ld      a4, 0(a0)
    li      a5, (C_SIZE / 8)
    mul     a3, a3, a5
    slli    a3, a3, 3
    add     a3, a3, a4
    sd      a3, 0(a2)
    li      a0, 0
    ret
END_FUNCTION quic_conn_at

/* quic_stream_at(table_offset, index, slot_offset): map a valid table
 * index to the state-relative byte offset of its slot. All words are u64.
 */
LOCAL_FUNCTION quic_stream_at
    UNWIND_END_PROLOGUE
    ld      a3, 0(a1)
    ld      a4, 0(a0)
    li      a5, S_SIZE
    mul     a3, a3, a5
    add     a3, a3, a4
    sd      a3, 0(a2)
    li      a0, 0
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
    ld      a3, 0(a1)
    ld      a4, 0(a0)
    sub     a3, a3, a4
    li      a5, 762601
    mul     a3, a3, a5
    srli    a3, a3, 28
    sd      a3, 0(a2)
    li      a0, 0
    ret
END_FUNCTION quic_stream_index

/* ---------------------------------------------------------------- Variable-length integers */

/* quic_vlen(v, bytes): read a u64 below 2^62, write its shortest varint width, return status 0. */
LOCAL_FUNCTION quic_vlen
    UNWIND_END_PROLOGUE
    ld      t0, 0(a0)
    li      t1, 64
    bltu    t0, t1, 1f
    li      t1, 16384
    bltu    t0, t1, 2f
    li      t1, (1 << 30)
    bltu    t0, t1, 4f
    li      t0, 8
    j       9f
1:  li      t0, 1
    j       9f
2:  li      t0, 2
    j       9f
4:  li      t0, 4
9:  sd      t0, 0(a1)
    li      a0, 0
    ret
END_FUNCTION quic_vlen

/* quic_vput(value, available, out) -> status; out holds the width and wire bytes. */
LOCAL_FUNCTION quic_vput
    UNWIND_END_PROLOGUE
    ld      a3, 0(a0)
    li      a4, 1
    li      a5, 64
    bltu    a3, a5, 1f
    li      a4, 2
    li      a5, 16384
    bltu    a3, a5, 5f
    li      a4, 4
    li      a5, (1 << 30)
    bltu    a3, a5, 4f
    li      a4, 8
    li      a5, 3
    slli    a5, a5, 62
    j       2f
4:  li      a5, 1
    slli    a5, a5, 31
    j       2f
5:  li      a5, 0x4000
2:  or      a3, a3, a5
1:  ld      a5, 0(a1)
    bltu    a5, a4, 8f
    sd      a4, 0(a2)
    addi    a5, a2, 8
    add     a5, a5, a4
3:  addi    a5, a5, -1
    sb      a3, 0(a5)
    srli    a3, a3, 8
    addi    a4, a4, -1
    bnez    a4, 3b
    li      a0, 0
    ret
8:  li      a0, QUIC_BUFFER_TOO_SMALL
    ret
END_FUNCTION quic_vput

/* Pass aligned, disjoint slots to the encoder. The caller reserves the wire extent. */
.macro QUIC_VPUT_WIRE off
    sd      a1, (\off + 0)(sp)
    li      a2, 8
    sd      a2, (\off + 8)(sp)
    sd      a0, (\off + 32)(sp)
    addi    a0, sp, (\off + 0)
    addi    a1, sp, (\off + 8)
    addi    a2, sp, (\off + 16)
    call    quic_vput
    beqz    a0, 97f
    ebreak
97:
    ld      a0, (\off + 32)(sp)
    addi    a1, sp, (\off + 24)
    ld      a2, (\off + 16)(sp)
    MOVE_BYTES_FORWARD
.endm

/* quic_vput2(value, out) -> status: value below 16384, two-byte varint. */
LOCAL_FUNCTION quic_vput2
    UNWIND_END_PROLOGUE
    ld      a2, 0(a0)
    srli    a3, a2, 8
    ori     a3, a3, 0x40
    sb      a3, 0(a1)
    sb      a2, 1(a1)
    li      a0, 0
    ret
END_FUNCTION quic_vput2

/* quic_vget(wire, available, out) -> status; out holds width and value. */
LOCAL_FUNCTION quic_vget
    UNWIND_END_PROLOGUE
    ld      a5, 0(a1)
    beqz    a5, 8f
    lbu     a3, 0(a0)
    srli    a4, a3, 6
    li      a6, 1
    sll     a4, a6, a4
    bltu    a5, a4, 8f
    sd      a4, 0(a2)
    andi    a5, a3, 0x3F
1:  bgeu    a6, a4, 2f
    add     a7, a0, a6
    lbu     a7, 0(a7)
    slli    a5, a5, 8
    or      a5, a5, a7
    addi    a6, a6, 1
    j       1b
2:  sd      a5, 8(a2)
    li      a0, 0
    ret
8:  li      a0, 2
    ret
END_FUNCTION quic_vget

/*
 * Stage min(end - cursor, 8) bytes in aligned caller slots, then adapt the
 * decoder result to the enclosing parser's cursor and value registers.
 * Copy length depends only on the supplied extent; decoding uses the wire tag.
 */
.set VGET_FRAME, 48
.macro QUIC_VGET_WIRE off
    bgeu    a0, a1, 96f
    sd      a0, (\off + 32)(sp)
    sub     a3, a1, a0
    li      a4, 8
    bleu    a3, a4, 95f
    mv      a3, a4
95: sd      a3, (\off + 8)(sp)
    addi    a4, sp, \off
    li      a5, 0
97: add     a6, a0, a5
    lbu     a6, 0(a6)
    add     a7, a4, a5
    sb      a6, 0(a7)
    addi    a5, a5, 1
    bltu    a5, a3, 97b
    mv      a0, a4
    addi    a1, a4, 8
    addi    a2, a4, 16
    call    quic_vget
    bnez    a0, 96f
    ld      a2, (\off + 16)(sp)
    ld      a1, (\off + 24)(sp)
    ld      a0, (\off + 32)(sp)
    add     a0, a0, a2
    j       98f
96: li      a0, 0
    li      a1, 0
98:
.endm

/* quic_put16(v, out) -> status: low 16 bits in big endian. A leaf. */
LOCAL_FUNCTION quic_put16
    UNWIND_END_PROLOGUE
    lwu     a2, 0(a0)
    srli    a2, a2, 8
    sb      a2, 0(a1)
    lbu     a2, 0(a0)
    sb      a2, 1(a1)
    li      a0, 0
    ret
END_FUNCTION quic_put16

/* quic_put24(value, out) -> status: low 24 bits in network order. */
LOCAL_FUNCTION quic_put24
    UNWIND_END_PROLOGUE
    ld      a2, 0(a0)
    srli    t0, a2, 16
    sb      t0, 0(a1)
    srli    t0, a2, 8
    sb      t0, 1(a1)
    sb      a2, 2(a1)
    li      a0, 0
    ret
END_FUNCTION quic_put24

/* quic_get24(p, out) -> status; writes the big-endian value as a u64. */
LOCAL_FUNCTION quic_get24
    UNWIND_END_PROLOGUE
    lbu     t0, 0(a0)
    lbu     t1, 1(a0)
    lbu     t2, 2(a0)
    slli    t0, t0, 16
    slli    t1, t1, 8
    or      t0, t0, t1
    or      t0, t0, t2
    sd      t0, 0(a1)
    li      a0, 0
    ret
END_FUNCTION quic_get24

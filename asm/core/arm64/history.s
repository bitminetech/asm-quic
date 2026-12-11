/*
 * quic_history_reserve(state, request): reserve new chronological entries.
 * On pressure, retain only the suffix after the oldest eligible live
 * endpoint, then compact or allocate before publishing any state change.
 */
LOCAL_FUNCTION quic_history_reserve
    ENTER   0
    mov     x27, x0
    ldr     x19, [x1, #QHR_SLOTS]
    cbz     x19, 9f
    ldr     x9, [x27, #ST_HEAP_SIZE]
    cmp     x19, x9
    b.hi    8f
    ldr     x20, [x1, #QHR_CONN]
    add     x20, x27, x20
    ldr     x9, [x20, #C_SENT]
    add     x9, x27, x9                    /* ring base */
    ldr     x10, [x20, #C_SENT_CAP]
    add     x21, x9, x10, lsl #7            /* descriptor */
    ldp     x22, x23, [x21, #QPH_OFFSET]
    ldr     x24, [x21, #QPH_COUNT]
    sub     x11, x23, x24
    cmp     x19, x11
    b.ls    9f

    /* Scan the chronological ring, wrapping at the descriptor. */
    ldr     x11, [x20, #C_RTT_FIRST]
    ldr     x12, [x20, #C_SENT_HEAD]
    ldr     x13, [x20, #C_SENT_COUNT]
    add     x12, x9, x12, lsl #7
    add     x25, x27, x22                   /* first retained history entry */
    cmn     x11, #1
    b.eq    2f
1:  cbz     x13, 2f
    ldr     x14, [x12, #SR_INFO]
    lsr     x14, x14, #24
    and     x14, x14, #(SRF_LIVE | SRF_ELICIT)
    cmp     x14, #(SRF_LIVE | SRF_ELICIT)
    b.ne    11f
    ldr     x14, [x12, #SR_TIME]
    cmp     x14, x11
    b.hi    3f
11: add     x12, x12, #SR_SIZE
    cmp     x12, x21
    csel    x12, x9, x12, eq
    sub     x13, x13, #1
    b       1b

2:  mov     x24, #0
    b       4f
3:  cbz     x24, 4f
    ldr     x9, [x25, #QPH_TIME]
    cmp     x9, x14
    b.hi    4f
    add     x25, x25, #QPH_ENTRY_SIZE
    sub     x24, x24, #1
    b       3b

4:  add     x10, x19, x24
    mov     x26, x22
    cmp     x10, x23
    b.ls    5f
    mov     x9, #QPH_ENTRY_SIZE
    mul     x0, x10, x9
    bl      quic_heap_alloc
    cbz     x0, 8f
    mov     x26, x0
    add     x9, x27, x26
    ldur    w10, [x9, #(HB_ORDER - HB_HEADER)]
    mov     x9, #1
    lsl     x9, x9, x10
    sub     x9, x9, #HB_HEADER
    mov     x10, #QPH_ENTRY_SIZE
    udiv    x23, x9, x10

5:  add     x9, x27, x26
    cmp     x9, x25
    b.eq    7f
    mov     x10, x24
6:  cbz     x10, 7f
    ldp     x11, x12, [x25]
    ldr     x13, [x25, #QPH_INFO]
    stp     x11, x12, [x9]
    str     x13, [x9, #QPH_INFO]
    add     x25, x25, #QPH_ENTRY_SIZE
    add     x9, x9, #QPH_ENTRY_SIZE
    sub     x10, x10, #1
    b       6b

7:  stp     x26, x23, [x21, #QPH_OFFSET]
    str     x24, [x21, #QPH_COUNT]
    cmp     x22, x26
    b.eq    9f
    mov     x0, x22
    bl      quic_heap_free
9:  mov     x0, #QUIC_OK
    b       10f
8:  mov     x0, #QUIC_BUFFER_TOO_SMALL
10: LEAVE   0
END_FUNCTION quic_history_reserve

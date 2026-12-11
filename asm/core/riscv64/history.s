/*
 * quic_history_reserve(state, request): reserve new chronological entries.
 * On pressure, retain only the suffix after the oldest eligible live
 * endpoint, then compact or allocate before publishing any state change.
 */
LOCAL_FUNCTION quic_history_reserve
    ENTER   0
    mv      s9, a0
    ld      s1, QHR_SLOTS(a1)
    beqz    s1, 9f
    ld      t0, ST_HEAP_SIZE(s9)
    bgtu    s1, t0, 8f
    ld      s2, QHR_CONN(a1)
    add     s2, s9, s2
    LDX     t0, s2, C_SENT
    add     t0, s9, t0                     # ring base
    LDX     t1, s2, C_SENT_CAP
    slli    t1, t1, 7
    add     s3, t0, t1                     # descriptor
    ld      s4, QPH_OFFSET(s3)
    ld      s5, QPH_CAP(s3)
    ld      s6, QPH_COUNT(s3)
    sub     t2, s5, s6
    bleu    s1, t2, 9f

    /* Scan the chronological ring, wrapping at the descriptor. */
    LDX     t2, s2, C_RTT_FIRST
    LDX     t3, s2, C_SENT_HEAD
    LDX     t4, s2, C_SENT_COUNT
    slli    t3, t3, 7
    add     t3, t0, t3
    add     s7, s9, s4                     # first retained history entry
    li      t5, NONE
    beq     t2, t5, 2f
1:  beqz    t4, 2f
    ld      t5, SR_INFO(t3)
    srli    t5, t5, 24
    andi    t5, t5, (SRF_LIVE | SRF_ELICIT)
    li      t6, (SRF_LIVE | SRF_ELICIT)
    bne     t5, t6, 11f
    ld      t5, SR_TIME(t3)
    bgtu    t5, t2, 3f
11: addi    t3, t3, SR_SIZE
    bne     t3, s3, 12f
    mv      t3, t0
12: addi    t4, t4, -1
    j       1b

2:  li      s6, 0
    j       4f
3:  beqz    s6, 4f
    ld      t0, QPH_TIME(s7)
    bgtu    t0, t5, 4f
    addi    s7, s7, QPH_ENTRY_SIZE
    addi    s6, s6, -1
    j       3b

4:  add     t1, s1, s6
    mv      s8, s4
    bleu    t1, s5, 5f
    li      t0, QPH_ENTRY_SIZE
    mul     a0, t1, t0
    call    quic_heap_alloc
    beqz    a0, 8f
    mv      s8, a0
    add     t0, s9, s8
    lwu     t1, (HB_ORDER - HB_HEADER)(t0)
    li      t0, 1
    sll     t0, t0, t1
    addi    t0, t0, -HB_HEADER
    li      t1, QPH_ENTRY_SIZE
    divu    s5, t0, t1

5:  add     t0, s9, s8
    beq     t0, s7, 7f
    mv      t1, s6
6:  beqz    t1, 7f
    ld      t2, QPH_PN(s7)
    ld      t3, QPH_TIME(s7)
    ld      t4, QPH_INFO(s7)
    sd      t2, QPH_PN(t0)
    sd      t3, QPH_TIME(t0)
    sd      t4, QPH_INFO(t0)
    addi    s7, s7, QPH_ENTRY_SIZE
    addi    t0, t0, QPH_ENTRY_SIZE
    addi    t1, t1, -1
    j       6b

7:  sd      s8, QPH_OFFSET(s3)
    sd      s5, QPH_CAP(s3)
    sd      s6, QPH_COUNT(s3)
    beq     s4, s8, 9f
    mv      a0, s4
    call    quic_heap_free
9:  li      a0, QUIC_OK
    j       10f
8:  li      a0, QUIC_BUFFER_TOO_SMALL
10: LEAVE   0
END_FUNCTION quic_history_reserve

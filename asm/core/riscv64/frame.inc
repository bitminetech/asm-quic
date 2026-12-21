/*
 * Frame and helper macros of the RISC-V core (RISC-V ELF psABI, LP64D).
 * The functions and their steps follow the ARM64 core one for one, with its
 * registers x0-x7 as a0-a7, x9-x15 as t0-t6, x19-x26 as s1-s8, d0-d7 as
 * fa0-fa7 and d16-d17 as ft0-ft1. Inside quic_step, s9 holds the state
 * and s10 the scratch; no function changes them.
 */

.set FL, 112                        /* ra, s0-s11 */

/*
 * Frame of a non-leaf function: ra and s0-s11 at sp, extra bytes of locals
 * at sp + FL (ARM64 [sp, k] for k below extra), then locals at
 * sp + FL + extra (ARM64 [sp, extra + 96 + k]). Both are multiples of 16.
 */
/* Lookup callers leave s9-s11 untouched. Use the first unused save word for the result. */
.macro ENTER locals, extra=0, lookup=0
    addi    sp, sp, -(FL + \extra + \locals)
    UNWIND_ALLOC (FL + \extra + \locals)
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s0, 8(sp)
    UNWIND_SAVE s0, 8
    sd      s1, 16(sp)
    UNWIND_SAVE s1, 16
    sd      s2, 24(sp)
    UNWIND_SAVE s2, 24
    sd      s3, 32(sp)
    UNWIND_SAVE s3, 32
    sd      s4, 40(sp)
    UNWIND_SAVE s4, 40
    sd      s5, 48(sp)
    UNWIND_SAVE s5, 48
    sd      s6, 56(sp)
    UNWIND_SAVE s6, 56
    sd      s7, 64(sp)
    UNWIND_SAVE s7, 64
    sd      s8, 72(sp)
    UNWIND_SAVE s8, 72
    .if \lookup == 0
    sd      s9, 80(sp)
    UNWIND_SAVE s9, 80
    sd      s10, 88(sp)
    UNWIND_SAVE s10, 88
    sd      s11, 96(sp)
    UNWIND_SAVE s11, 96
    .endif
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE locals, extra=0, lookup=0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    ld      s0, 8(sp)
    UNWIND_RESTORE s0
    ld      s1, 16(sp)
    UNWIND_RESTORE s1
    ld      s2, 24(sp)
    UNWIND_RESTORE s2
    ld      s3, 32(sp)
    UNWIND_RESTORE s3
    ld      s4, 40(sp)
    UNWIND_RESTORE s4
    ld      s5, 48(sp)
    UNWIND_RESTORE s5
    ld      s6, 56(sp)
    UNWIND_RESTORE s6
    ld      s7, 64(sp)
    UNWIND_RESTORE s7
    ld      s8, 72(sp)
    UNWIND_RESTORE s8
    .if \lookup == 0
    ld      s9, 80(sp)
    UNWIND_RESTORE s9
    ld      s10, 88(sp)
    UNWIND_RESTORE s10
    ld      s11, 96(sp)
    UNWIND_RESTORE s11
    .endif
    addi    sp, sp, (FL + \extra + \locals)
    UNWIND_FREE (FL + \extra + \locals)
    UNWIND_END_EPILOGUE
    ret
.endm

/* reg = state + the u64 at state + field: a table base. */
.macro TABLE reg, field
    ld      \reg, \field(s9)
    add     \reg, s9, \reg
.endm

/* reg = the config field of the state. */
.macro CFG reg, field
    ld      \reg, (ST_CONFIG + \field)(s9)
.endm

/* reg = scratch + off. */
.macro SCR reg, off
    li      \reg, \off
    add     \reg, s10, \reg
.endm

/* reg = the u64 at scratch + off, for any off. */
.macro LDSC reg, off
    li      \reg, \off
    add     \reg, s10, \reg
    ld      \reg, 0(\reg)
.endm

/* reg = the u64 at base + off. Uses t6 when off is above 2047; reg may be t6. */
.macro LDX reg, base, off
    .if (\off) > 2047
    addi    t6, \base, 2047
    ld      \reg, ((\off) - 2047)(t6)
    .else
    ld      \reg, (\off)(\base)
    .endif
.endm

/* The u64 at base + off = reg. Uses t6 when off is above 2047; reg is not t6 then. */
.macro SDX reg, base, off
    .if (\off) > 2047
    addi    t6, \base, 2047
    sd      \reg, ((\off) - 2047)(t6)
    .else
    sd      \reg, (\off)(\base)
    .endif
.endm

/* reg = base + off, for any off of 0 or more. Uses t6 when off is above 4094. */
.macro ADDX reg, base, off
    .if (\off) > 4094
    li      t6, (\off)
    add     \reg, \base, t6
    .elseif (\off) > 2047
    addi    \reg, \base, 2047
    addi    \reg, \reg, ((\off) - 2047)
    .else
    addi    \reg, \base, (\off)
    .endif
.endm

/* reg = reg & v, for any v. Uses t6 when v is not an andi immediate; reg is not t6 then. */
.macro ANDV reg, v
    .if ((\v) >= -2048) && ((\v) <= 2047)
    andi    \reg, \reg, (\v)
    .else
    li      t6, (\v)
    and     \reg, \reg, t6
    .endif
.endm

/* reg = reg | v, for any v. Uses t6 when v is not an ori immediate; reg is not t6 then. */
.macro ORV reg, v
    .if ((\v) >= -2048) && ((\v) <= 2047)
    ori     \reg, \reg, (\v)
    .else
    li      t6, (\v)
    or      \reg, \reg, t6
    .endif
.endm

/* reg = reg & ~v, for any v (ARM64 bic). Uses t6 when ~v is not an andi immediate; reg is not t6 then. */
.macro BICV reg, v
    .if ((~(\v)) >= -2048) && ((~(\v)) <= 2047)
    andi    \reg, \reg, ~(\v)
    .else
    li      t6, ~(\v)
    and     \reg, \reg, t6
    .endif
.endm

/* Frame of a function that keeps only ra. */
.macro FRAME
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
.endm

.macro UNFRAME
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
.endm

/* A ByteList header at off(base): size, offset 24, count (a register). Uses t6; count is not t6. */
.macro BYTELIST base, off, size, count
    sd      \count, (\off + 16)(\base)
    li      t6, \size
    sd      t6, \off(\base)
    li      t6, QUIC_BL_FIXED
    sd      t6, (\off + 8)(\base)
.endm

/* Call the PTO leaf with two stack words. On overflow use the largest
 * unsigned duration, allowing the caller's deadline calculation to saturate. */
.macro PTO_PERIOD space
    sd      \space, FL(sp)
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_pto_period
    bnez    a0, 91f
    ld      a0, (FL + 8)(sp)
    j       92f
91:
    li      a0, -1
92:
.endm

/* Saturating 3 * period, for callers which wait for three probes. */
.macro PTO_TRIPLE
    add     t1, a0, a0
    bltu    t1, a0, 93f
    add     a0, a0, t1
    bgeu    a0, t1, 94f
93:
    li      a0, -1
94:
.endm

/* The last finite deadline is NONE - 1. */
.macro PTO_DEADLINE origin
    add     t0, \origin, a0
    bltu    t0, a0, 95f
    li      t1, -1
    bne     t0, t1, 96f
95:
    li      t0, -2
96:
.endm

/* Map a packet number space to a pointer in the current connection.
 * Use two new stack words after the existing locals. The space ID is in
 * the second argument register, and valid IDs always yield status zero.
 */
.set SPACE_PTR_LOCALS, 16
.macro SPACE_PTR locals, extra=0, index=a1
    sd      \index, (FL + \extra + \locals)(sp)
    addi    a0, sp, (FL + \extra + \locals)
    addi    a1, sp, (FL + \extra + \locals + 8)
    call    quic_space
    ld      a0, (FL + \extra + \locals + 8)(sp)
    add     a0, s1, a0
.endm

/* Borrow separate index and output words after the existing locals.
 * Valid indices always yield status zero. Materialize the pointer here,
 * using the caller's state base and the returned portable offset.
 */
.set STREAM_PTR_LOCALS, 16
.macro STREAM_PTR locals=0, extra=0, index=a0
    sd      \index, (FL + \extra + \locals)(sp)
    addi    a0, s9, ST_STREAM_OFF
    addi    a1, sp, (FL + \extra + \locals)
    addi    a2, sp, (FL + \extra + \locals + 8)
    call    quic_stream_at
    ld      a0, (FL + \extra + \locals + 8)(sp)
    add     a0, s9, a0
.endm

/* Lend the connection index and result words in the caller frame. */
.set CONN_PTR_LOCALS, 16
.macro CONN_PTR
    sd      a0, FL(sp)
    addi    a0, s9, ST_CONN_OFF
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_conn_at
    ld      a0, (FL + 8)(sp)
    add     a0, s9, a0
.endm

/* Reserve COPY_LOCALS after the caller's existing locals. The first word is
 * the length input. The second is the caller's next destination cursor.
 * Fixed-alignment argument bases are required at the function boundary.
 * Move unaligned slices directly in the caller. */
.set COPY_LOCALS, 16
.macro COPY_BYTES locals, extra=0
    sd      a2, (FL + \extra + \locals)(sp)
    add     a2, a0, a2
    sd      a2, (FL + \extra + \locals + 8)(sp)
    or      a2, a0, a1
    andi    a2, a2, 7
    bnez    a2, 9374f
    addi    a2, sp, (FL + \extra + \locals)
    call    quic_copy
    ld      a0, (FL + \extra + \locals + 8)(sp)
    j       9375f
9374:
    ld      a2, (FL + \extra + \locals)(sp)
    MOVE_BYTES_FORWARD
9375:
.endm

/* Copy forward. Within one buffer, the destination must precede the source. */
/* A fixed nonmultiple of eight always reaches the byte loop with data. */
.macro MOVE_BYTES_FORWARD fixed=0
    .if \fixed
    li      a2, \fixed
    .endif
    or      a3, a0, a1
    andi    a3, a3, 7
    bnez    a3, 9372f
    li      a4, 8
9371:
    bltu    a2, a4, 9372f
    ld      a5, 0(a1)
    sd      a5, 0(a0)
    addi    a0, a0, 8
    addi    a1, a1, 8
    addi    a2, a2, -8
    j       9371b
9372:
    .if (\fixed & 7) == 0
    beqz    a2, 9373f
    .endif
    lbu     a5, 0(a1)
    sb      a5, 0(a0)
    addi    a0, a0, 1
    addi    a1, a1, 1
    addi    a2, a2, -1
    .if (\fixed & 7)
    bnez    a2, 9372b
    .else
    j       9372b
    .endif
9373:
.endm

/* Use one stack word at the given local offset for the by-pointer count.
 * A potentially unaligned slice is cleared directly by the caller. */
.set ZERO_LOCALS, 16
.macro ZERO_BYTES locals, extra=0, check_alignment=0
    .if \check_alignment
    andi    a2, a0, 7
    bnez    a2, 9381f
    .endif
    sd      a1, (FL + \extra + \locals)(sp)
    addi    a1, sp, (FL + \extra + \locals)
    call    quic_zero
    .if \check_alignment
    j       9382f
9381:
    beqz    a1, 9382f
    sb      zero, 0(a0)
    addi    a0, a0, 1
    addi    a1, a1, -1
    j       9381b
9382:
    .endif
.endm

/* Borrow one request word and one result word from the caller frame. */
.set HEAP_ALLOC_LOCALS, 16
.macro HEAP_ALLOC locals=0, extra=0
    sd      a0, (FL + \extra + \locals)(sp)
    mv      a0, s9
    addi    a1, sp, (FL + \extra + \locals)
    addi    a2, sp, (FL + \extra + \locals + 8)
    call    quic_heap_alloc
    ld      a0, (FL + \extra + \locals + 8)(sp)
.endm

/* Borrow a temporary offset word in the caller's local frame. */
.set HEAP_FREE_LOCALS, 16
.macro HEAP_FREE locals
    sd      a0, (FL + \locals)(sp)
    addi    a1, sp, FL + \locals
    mv      a0, s9
    call    quic_heap_free
.endm

/* Marshal kind and size into the caller's 32-byte frame area. On success
 * reconstruct the action address locally from the returned offset. */
/* With direct=1 the list base itself occupies the scratch register. */
.macro APPEND_ACTION slot, failed, direct=0
    sd      a0, \slot(sp)
    sd      a1, (\slot + 8)(sp)
    .if \direct
    mv      a0, s10
    .else
    ld      a0, SC_ACTIONS(s10)
    .endif
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 16)
    call    quic_action
    bnez    a0, \failed
    ld      a0, (\slot + 16)(sp)
    .if \direct
    add     a0, s10, a0
    .else
    ld      t0, SC_ACTIONS(s10)
    add     a0, t0, a0
    .endif
.endm

/* Marshal the connection offset in a dead local word. */
.macro CONNECTION_REQUEST
    sub     t0, s1, s9
    sd      t0, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
.endm

.macro INITIAL_REQUEST extra
    sub     t0, s1, s9
    sd      t0, (FL + \extra + QDS_CONN)(sp)
    sd      zero, (FL + \extra + QDS_SPACE)(sp)
    mv      a0, s9
    addi    a1, sp, (FL + \extra)
.endm

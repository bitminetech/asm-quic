/*
 * Frame and helper macros of the ARM64 core (AAPCS64). x18 is never used.
 * Every function that calls keeps an x29 frame record.
 *
 * Inside quic_step, x27 holds the state and x28 the scratch; no function
 * changes them.
 */

/*
 * Frame of a non-leaf function: x29, x30, x19-x28 at sp + extra, then
 * locals at sp + extra + 96. extra bytes of locals sit below at sp.
 */
/* Lookup callers leave x25-x28 untouched. Use the first unused save word for the result. */
.macro ENTER locals, extra=0, lookup=0
    stp     x29, x30, [sp, #-(96 + \locals)]!
    UNWIND_SAVE_FPLR_X (96 + \locals)
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, (96 + \locals)
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, (96 + \locals)
    stp     x23, x24, [sp, #48]
    UNWIND_SAVE_REGP x23, x24, 48, (96 + \locals)
    .if \lookup == 0
    stp     x25, x26, [sp, #64]
    UNWIND_SAVE_REGP x25, x26, 64, (96 + \locals)
    stp     x27, x28, [sp, #80]
    UNWIND_SAVE_REGP x27, x28, 80, (96 + \locals)
    .endif
    .if \extra
    sub     sp, sp, #\extra
    UNWIND_ALLOC \extra
    .endif
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE locals, extra=0, lookup=0
    UNWIND_BEGIN_EPILOGUE
    .if \extra
    add     sp, sp, #\extra
    UNWIND_FREE \extra
    .endif
    .if \lookup == 0
    ldp     x27, x28, [sp, #80]
    UNWIND_RESTORE_REGP x27, x28, 80
    ldp     x25, x26, [sp, #64]
    UNWIND_RESTORE_REGP x25, x26, 64
    .endif
    ldp     x23, x24, [sp, #48]
    UNWIND_RESTORE_REGP x23, x24, 48
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #(96 + \locals)
    UNWIND_RESTORE_FPLR_X (96 + \locals)
    UNWIND_END_EPILOGUE
    ret
.endm

/* reg = the 64-bit constant v. */
.macro MOV64 reg, v
    movz    \reg, #((\v) & 0xFFFF)
    movk    \reg, #(((\v) >> 16) & 0xFFFF), lsl #16
    movk    \reg, #(((\v) >> 32) & 0xFFFF), lsl #32
    movk    \reg, #(((\v) >> 48) & 0xFFFF), lsl #48
.endm

/* A ByteList header at base + off: size, offset 24, count. Uses x17; count is not x17. */
.macro BYTELIST base, off, size, count
    str     \count, [\base, #(\off) + 16]
    MOV64   x17, \size
    str     x17, [\base, #\off]
    mov     x17, #QUIC_BL_FIXED
    str     x17, [\base, #(\off) + 8]
.endm

/* reg = scratch + off, for any offset. */
.macro SCR reg, off
    MOV64   \reg, \off
    add     \reg, x28, \reg
.endm

/* Call the PTO leaf with two stack words. On overflow use the largest
 * unsigned duration, allowing the caller's deadline calculation to saturate. */
.macro PTO_PERIOD space
    str     \space, [sp, #96]
    add     x1, sp, #96
    add     x2, sp, #104
    bl      quic_pto_period
    cbnz    x0, 91f
    ldr     x0, [sp, #104]
    b       92f
91:
    mov     x0, #-1
92:
.endm

/* Saturating 3 * period, for callers which wait for three probes. */
.macro PTO_TRIPLE
    adds    x9, x0, x0
    b.cs    93f
    adds    x0, x9, x0
    b.cc    94f
93:
    mov     x0, #-1
94:
.endm

/* The last finite deadline is NONE - 1. */
.macro PTO_DEADLINE origin
    adds    x9, \origin, x0
    b.cs    95f
    cmn     x9, #1
    b.ne    96f
95:
    mov     x9, #-2
96:
.endm

/* Map a packet number space to a pointer in the current connection.
 * Use two new stack words after the existing locals. The space ID is in
 * the second argument register, and valid IDs always yield status zero.
 */
.set SPACE_PTR_LOCALS, 16
.macro SPACE_PTR locals, extra=0, index=x1
    str     \index, [sp, #(96 + \extra + \locals)]
    add     x0, sp, #(96 + \extra + \locals)
    add     x1, sp, #(104 + \extra + \locals)
    bl      quic_space
    ldr     x0, [sp, #(104 + \extra + \locals)]
    add     x0, x19, x0
.endm

/* Borrow separate index and output words after the existing locals.
 * Valid indices always yield status zero. Materialize the pointer here,
 * using the caller's state base and the returned portable offset.
 */
.set STREAM_PTR_LOCALS, 16
.macro STREAM_PTR locals=0, extra=0, index=x0
    str     \index, [sp, #(96 + \extra + \locals)]
    add     x0, x27, #ST_STREAM_OFF
    add     x1, sp, #(96 + \extra + \locals)
    add     x2, sp, #(104 + \extra + \locals)
    bl      quic_stream_at
    ldr     x0, [sp, #(104 + \extra + \locals)]
    add     x0, x27, x0
.endm

/* Lend the connection index and result words in the caller frame. */
.set CONN_PTR_LOCALS, 16
.macro CONN_PTR
    str     x0, [sp, #96]
    add     x0, x27, #ST_CONN_OFF
    add     x1, sp, #96
    add     x2, sp, #104
    bl      quic_conn_at
    ldr     x0, [sp, #104]
    add     x0, x27, x0
.endm

/* Reserve COPY_LOCALS after the caller's existing locals. The first word is
 * the length input. The second is the caller's next destination cursor.
 * Fixed-alignment argument bases are required at the function boundary.
 * Move unaligned slices directly in the caller. */
.set COPY_LOCALS, 16
.macro COPY_BYTES locals, extra=0
    str     x2, [sp, #(96 + \extra + \locals)]
    add     x2, x0, x2
    str     x2, [sp, #(104 + \extra + \locals)]
    orr     x2, x0, x1
    tst     x2, #7
    b.ne    9374f
    add     x2, sp, #(96 + \extra + \locals)
    bl      quic_copy
    ldr     x0, [sp, #(104 + \extra + \locals)]
    b       9375f
9374:
    ldr     x2, [sp, #(96 + \extra + \locals)]
    MOVE_BYTES_FORWARD
9375:
.endm

/* Copy forward. Within one buffer, the destination must precede the source. */
/* A fixed nonmultiple of eight always reaches the byte loop with data. */
.macro MOVE_BYTES_FORWARD fixed=0
    .if \fixed
    mov     x2, #\fixed
    .endif
9371:
    cmp     x2, #8
    b.lo    9372f
    ldr     x3, [x1], #8
    str     x3, [x0], #8
    sub     x2, x2, #8
    b       9371b
9372:
    .if (\fixed & 7) == 0
    cbz     x2, 9373f
    .endif
    ldrb    w3, [x1], #1
    strb    w3, [x0], #1
    .if (\fixed & 7)
    subs    x2, x2, #1
    b.ne    9372b
    .else
    sub     x2, x2, #1
    b       9372b
    .endif
9373:
.endm

/* Use one stack word at the given local offset for the by-pointer count.
 * A potentially unaligned slice is cleared directly by the caller. */
.set ZERO_LOCALS, 16
.macro ZERO_BYTES locals, extra=0, check_alignment=0
    .if \check_alignment
    tst     x0, #7
    b.ne    9381f
    .endif
    str     x1, [sp, #(96 + \extra + \locals)]
    add     x1, sp, #(96 + \extra + \locals)
    bl      quic_zero
    .if \check_alignment
    b       9382f
9381:
    cbz     x1, 9382f
    strb    wzr, [x0], #1
    sub     x1, x1, #1
    b       9381b
9382:
    .endif
.endm

/* Borrow one request word and one result word from the caller frame. */
.set HEAP_ALLOC_LOCALS, 16
.macro HEAP_ALLOC locals=0, extra=0
    str     x0, [sp, #(96 + \extra + \locals)]
    mov     x0, x27
    add     x1, sp, #(96 + \extra + \locals)
    add     x2, sp, #(104 + \extra + \locals)
    bl      quic_heap_alloc
    ldr     x0, [sp, #(104 + \extra + \locals)]
.endm

/* Borrow a temporary offset word in the caller's local frame. */
.set HEAP_FREE_LOCALS, 16
.macro HEAP_FREE locals
    str     x0, [sp, #(96 + \locals)]
    add     x1, sp, #(96 + \locals)
    mov     x0, x27
    bl      quic_heap_free
.endm

/* Marshal kind and size into the caller's 32-byte frame area. On success
 * reconstruct the action address locally from the returned offset. */
/* With direct=1 the list base itself occupies the scratch register. */
.macro APPEND_ACTION slot, failed, direct=0
    add     x9, sp, #\slot
    stp     x0, x1, [x9]
    .if \direct
    mov     x0, x28
    .else
    ldr     x0, [x28, #SC_ACTIONS]
    .endif
    mov     x1, x9
    add     x2, x9, #16
    bl      quic_action
    cbnz    x0, \failed
    ldr     x0, [sp, #(\slot + 16)]
    .if \direct
    add     x0, x28, x0
    .else
    ldr     x9, [x28, #SC_ACTIONS]
    add     x0, x9, x0
    .endif
.endm

/* Marshal the connection offset in a dead local word. */
.macro CONNECTION_REQUEST
    sub     x9, x19, x27
    str     x9, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
.endm

.macro INITIAL_REQUEST extra
    sub     x9, x19, x27
    stp     x9, xzr, [sp, #(96 + \extra)]
    mov     x0, x27
    add     x1, sp, #(96 + \extra)
.endm

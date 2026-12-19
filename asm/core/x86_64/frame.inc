/*
 * Frame and helper macros of the x86-64 core (System V AMD64 psABI), AT&T
 * syntax. The functions and their steps follow the ARM64 core one for one.
 *
 * Inside quic_step, r15 holds the state and r14 the scratch; no function
 * changes them. The ARM64 x19 to x22 are rbx, rbp, r12 and r13 here; x23 to
 * x26 sit in the frame at X23(%rsp) to X26(%rsp).
 *
 * Constants in macros are written $(n): in a macro without named
 * parameters, the Mach-O assembler reads $0 to $9 as positional arguments.
 */

.set X23, 0
.set X24, 8
.set X25, 16
.set X26, 24

/*
 * Frame of a non-leaf function: rbx, rbp, r12-r15 pushed, then from rsp:
 * the x23-x26 slots (32 bytes), extra bytes at 32(%rsp) (ARM64 [sp, k] for
 * k below extra), then locals at 32 + extra (ARM64 [sp, extra + 96 + k]),
 * then 8 bytes so that rsp is 16-byte aligned at each call.
 */
/* Lookup callers preserve r14 and r15 without spilling them. Mode 1 also leaves r12 and r13 untouched. */
.macro ENTER locals, extra=0, lookup=0
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    .if \lookup != 1
    push    %r12
    UNWIND_PUSH %r12
    push    %r13
    UNWIND_PUSH %r13
    .endif
    .if \lookup == 0
    push    %r14
    UNWIND_PUSH %r14
    push    %r15
    UNWIND_PUSH %r15
    .endif
    sub     $(40 + \extra + \locals), %rsp
    UNWIND_ALLOC (40 + \extra + \locals)
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE locals, extra=0, lookup=0
    UNWIND_BEGIN_EPILOGUE
    add     $(40 + \extra + \locals), %rsp
    UNWIND_FREE (40 + \extra + \locals)
    .if \lookup == 0
    pop     %r15
    UNWIND_POP %r15
    pop     %r14
    UNWIND_POP %r14
    .endif
    .if \lookup != 1
    pop     %r13
    UNWIND_POP %r13
    pop     %r12
    UNWIND_POP %r12
    .endif
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
.endm

/* Frame of a function that keeps no register: 8 bytes, so rsp is 16-byte aligned at each call. */
.macro FRAME
    sub     $(8), %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
.endm

.macro UNFRAME
    UNWIND_BEGIN_EPILOGUE
    add     $(8), %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
.endm

/* reg = state + the u64 at state + field: a table base. */
.macro TABLE reg, field
    mov     \field(%r15), \reg
    add     %r15, \reg
.endm

/* reg = the config field of the state. */
.macro CFG reg, field
    mov     (ST_CONFIG + \field)(%r15), \reg
.endm

/* reg = scratch + off. */
.macro SCR reg, off
    lea     \off(%r14), \reg
.endm

/* A ByteList header at off(base): size, offset 24, count (a register). */
.macro BYTELIST base, off, size, count
    mov     \count, (\off + 16)(\base)
    movq    $\size, \off(\base)
    movq    $QUIC_BL_FIXED, (\off + 8)(\base)
.endm

/*
 * Scratch words of the x86-64 core for values that ARM64 callees read from
 * their caller's x23 to x26, which are frame slots here (ARM64 never uses
 * scratch 32 to 63).
 */
.set SC_PACKET, 32                      /* the packet of quic_packet_build (ARM64 x23) */
.set SC_SLOT, 40                        /* the stream slot of quic_stream_out (ARM64 x25) */
.set SC_SPREC, 48                       /* the space record of quic_packet_build (ARM64 x26) */
.set SC_X86_END, 56
.if SC_X86_END > SC_ROOM
.error "x86-64 scratch words overlap SC_FRAME"
.endif


/* Call the PTO leaf with two stack words. On overflow use the largest
 * unsigned duration, allowing the caller's deadline calculation to saturate. */
.macro PTO_PERIOD space
    mov     \space, 32(%rsp)
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    quic_pto_period
    test    %rax, %rax
    jnz     91f
    mov     40(%rsp), %rax
    jmp     92f
91:
    mov     $(-1), %rax
92:
.endm

/* Saturating 3 * period, for callers which wait for three probes. */
.macro PTO_TRIPLE
    mov     %rax, %r8
    add     %rax, %rax
    jc      93f
    add     %r8, %rax
    jnc     94f
93:
    mov     $(-1), %rax
94:
.endm

/* The last finite deadline is NONE - 1. */
.macro PTO_DEADLINE origin
    add     \origin, %rax
    jc      95f
    cmp     $(-1), %rax
    jne     96f
95:
    mov     $(-2), %rax
96:
.endm

/* Map a packet number space to a pointer in the current connection.
 * Use two new stack words after the existing locals. The space ID is in
 * the second argument register, and valid IDs always yield status zero.
 */
.set SPACE_PTR_LOCALS, 16
.macro SPACE_PTR locals, extra=0, index=%rsi
    mov     \index, (32 + \extra + \locals)(%rsp)
    lea     (32 + \extra + \locals)(%rsp), %rdi
    lea     (40 + \extra + \locals)(%rsp), %rsi
    call    quic_space
    mov     (40 + \extra + \locals)(%rsp), %rax
    lea     (%rbx,%rax), %rax
.endm

/* Borrow separate index and output words after the existing locals.
 * Valid indices always yield status zero. Materialize the pointer here,
 * using the caller's state base and the returned portable offset.
 */
.set STREAM_PTR_LOCALS, 16
.macro STREAM_PTR locals=0, extra=0, index=%rdi
    mov     \index, (32 + \extra + \locals)(%rsp)
    lea     ST_STREAM_OFF(%r15), %rdi
    lea     (32 + \extra + \locals)(%rsp), %rsi
    lea     (40 + \extra + \locals)(%rsp), %rdx
    call    quic_stream_at
    mov     (40 + \extra + \locals)(%rsp), %rax
    lea     (%r15,%rax), %rax
.endm

/* Lend the connection index and result words in the caller frame. */
.set CONN_PTR_LOCALS, 16
.macro CONN_PTR
    mov     %rdi, 32(%rsp)
    lea     ST_CONN_OFF(%r15), %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    quic_conn_at
    mov     40(%rsp), %rax
    lea     (%r15,%rax), %rax
.endm

/* Reserve COPY_LOCALS after the caller's existing locals. The first word is
 * the length input. The second is the caller's next destination cursor.
 * Fixed-alignment argument bases are required at the function boundary.
 * Move unaligned slices directly in the caller. */
.set COPY_LOCALS, 16
.macro COPY_BYTES locals, extra=0
    mov     %rdi, %rcx
    or      %rsi, %rcx
    test    $(7), %cl
    jnz     9374f
    mov     %rdx, (32 + \extra + \locals)(%rsp)
    lea     (%rdi, %rdx), %rcx
    mov     %rcx, (40 + \extra + \locals)(%rsp)
    lea     (32 + \extra + \locals)(%rsp), %rdx
    call    quic_copy
    mov     (32 + \extra + \locals)(%rsp), %rdx
    mov     (40 + \extra + \locals)(%rsp), %rax
    jmp     9375f
9374:
    MOVE_BYTES_FORWARD
9375:
.endm

/* Copy forward. Within one buffer, the destination must precede the source. */
.macro MOVE_BYTES_FORWARD
    mov     %rdx, %rcx
    rep movsb
    mov     %rdi, %rax
.endm

/* Use one stack word at the given local offset for the by-pointer count.
 * A potentially unaligned slice is cleared directly by the caller. */
.set ZERO_LOCALS, 16
.macro ZERO_BYTES locals, extra=0, check_alignment=0
    .if \check_alignment
    test    $(7), %dil
    jnz     9381f
    .endif
    mov     %rsi, (32 + \extra + \locals)(%rsp)
    lea     (32 + \extra + \locals)(%rsp), %rsi
    call    quic_zero
    .if \check_alignment
    jmp     9382f
9381:
    mov     %rsi, %rcx
    xor     %eax, %eax
    rep stosb
9382:
    .endif
.endm

/* Borrow one request word and one result word from the caller frame. */
.set HEAP_ALLOC_LOCALS, 16
.macro HEAP_ALLOC locals=0, extra=0
    mov     %rdi, (32 + \extra + \locals)(%rsp)
    mov     %r15, %rdi
    lea     (32 + \extra + \locals)(%rsp), %rsi
    lea     (40 + \extra + \locals)(%rsp), %rdx
    call    quic_heap_alloc
    mov     (40 + \extra + \locals)(%rsp), %rax
.endm

/* Borrow a temporary offset word in the caller's local frame. */
.set HEAP_FREE_LOCALS, 16
.macro HEAP_FREE locals
    mov     %rdi, (32 + \locals)(%rsp)
    lea     (32 + \locals)(%rsp), %rsi
    mov     %r15, %rdi
    call    quic_heap_free
.endm

/* Marshal kind and size into the caller's 32-byte frame area. On success
 * reconstruct the action address locally from the returned offset. */
.macro APPEND_ACTION slot, failed
    mov     %rdi, \slot(%rsp)
    mov     %rsi, (\slot + 8)(%rsp)
    mov     SC_ACTIONS(%r14), %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 16)(%rsp), %rdx
    call    quic_action
    test    %rax, %rax
    jnz     \failed
    mov     (\slot + 16)(%rsp), %rax
    add     SC_ACTIONS(%r14), %rax
.endm

/* The TLS dispatch and finish paths can lend X23. Frame parsing
 * retains X23 across confirmation and lends X24 instead. */
.macro CONNECTION_REQUEST off=0
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, \off(%rsp)
    mov     %r15, %rdi
    .if \off
    lea     \off(%rsp), %rsi
    .else
    mov     %rsp, %rsi
    .endif
.endm

/* Final call before restoring rbx. Both X23 and X24 are dead. */
.macro INITIAL_REQUEST
    sub     %r15, %rbx
    mov     %rbx, X23(%rsp)
    xor     %eax, %eax
    mov     %rax, X24(%rsp)
    mov     %r15, %rdi
    mov     %rsp, %rsi
.endm

/*
 * The certificate of the libp2p TLS handshake (libp2p/specs tls/tls.md):
 * DER reading, the checks of a peer certificate, and the host key signature
 * of the libp2p Public Key Extension. In the checks, r12 holds the work area
 * and r13 the context (ARM64 x23 and x24), so the helpers read them.
 */

/* ---------------------------------------------------------------- DER */

/* quic_der_next(base, extent, tlv) reads a canonical DER header.
 * extent holds the byte count and byte offset from the aligned base. tlv
 * holds the tag and offsets relative to the DER cursor on success.
 */
LOCAL_FUNCTION quic_der_next
    UNWIND_END_PROLOGUE
    add     8(%rsi), %rdi
    mov     (%rsi), %rcx
    cmp     $2, %rcx
    jb      8f
    movzbl  (%rdi), %r8d
    test    %r8d, %r8d
    jz      8f
    mov     %r8d, %eax
    and     $0x1f, %eax
    cmp     $0x1f, %eax
    je      8f
    movzbl  1(%rdi), %r9d
    mov     $2, %r10d
    cmp     $0x80, %r9d
    jb      1f
    cmp     $0x81, %r9d
    je      2f
    cmp     $0x82, %r9d
    jne     8f
    cmp     $4, %rcx
    jb      8f
    movzbl  2(%rdi), %r9d
    test    %r9d, %r9d
    jz      8f
    shl     $8, %r9d
    movzbl  3(%rdi), %eax
    or      %eax, %r9d
    mov     $4, %r10d
    jmp     1f
2:  cmp     $3, %rcx
    jb      8f
    movzbl  2(%rdi), %r9d
    cmp     $0x80, %r9d
    jb      8f
    mov     $3, %r10d
1:  lea     (%r10,%r9), %r11
    cmp     %rcx, %r11
    ja      8f
    mov     %r8, QUIC_DER_TLV_TAG(%rdx)
    mov     %r10, QUIC_DER_TLV_START(%rdx)
    mov     %r11, QUIC_DER_TLV_STOP(%rdx)
    xor     %eax, %eax
    ret
8:  mov     $QUIC_INVALID_ARGUMENT, %eax
    ret
END_FUNCTION quic_der_next

/* The cursor and end lie in the enclosing certificate buffer. Its
 * aligned backing range also covers the bytes before the certificate cursor
 * in TLS. Borrow the aligned window through end and store its DER offset.
 */
.macro DER_NEXT_LEGACY slot
    sub     %rdi, %rsi
    jb      90f
    mov     %rsi, \slot(%rsp)
    mov     %rdi, (\slot + 16)(%rsp)
    mov     %rdx, (\slot + 24)(%rsp)
    mov     %rdi, %rax
    and     $7, %eax
    mov     %rax, (\slot + 8)(%rsp)
    sub     %rax, %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 32)(%rsp), %rdx
    call    quic_der_next
    test    %rax, %rax
    jnz     90f
    mov     (\slot + 16)(%rsp), %rdi
    mov     (\slot + 24)(%rsp), %rdx
    mov     (\slot + 32 + QUIC_DER_TLV_TAG)(%rsp), %r8
    mov     (\slot + 32 + QUIC_DER_TLV_START)(%rsp), %r9
    mov     (\slot + 32 + QUIC_DER_TLV_STOP)(%rsp), %r10
    add     %rdi, %r9
    add     %rdi, %r10
    mov     %r8, (%rdx)
    mov     %r9, 8(%rdx)
    mov     %r10, 16(%rdx)
    mov     $(1), %eax
    jmp     91f
90: xor     %eax, %eax
91:
.endm

/* quic_der_take(base, tag, extent, tlv) reads a canonical DER header of tag.
 * extent holds the byte count and byte offset from the aligned base.
 * The output uses offsets relative to the DER cursor.
 */
LOCAL_FUNCTION quic_der_take
    UNWIND_END_PROLOGUE
    add     8(%rdx), %rdi
    mov     %rcx, %r11
    mov     (%rdx), %rcx
    mov     %r11, %rdx
    cmp     $2, %rcx
    jb      8f
    movzbl  (%rdi), %r8d
    test    %r8d, %r8d
    jz      8f
    mov     %r8d, %eax
    and     $0x1f, %eax
    cmp     $0x1f, %eax
    je      8f
    cmp     (%rsi), %r8
    jne     8f
    movzbl  1(%rdi), %r9d
    mov     $2, %r10d
    cmp     $0x80, %r9d
    jb      1f
    cmp     $0x81, %r9d
    je      2f
    cmp     $0x82, %r9d
    jne     8f
    cmp     $4, %rcx
    jb      8f
    movzbl  2(%rdi), %r9d
    test    %r9d, %r9d
    jz      8f
    shl     $8, %r9d
    movzbl  3(%rdi), %eax
    or      %eax, %r9d
    mov     $4, %r10d
    jmp     1f
2:  cmp     $3, %rcx
    jb      8f
    movzbl  2(%rdi), %r9d
    cmp     $0x80, %r9d
    jb      8f
    mov     $3, %r10d
1:  lea     (%r10,%r9), %r11
    cmp     %rcx, %r11
    ja      8f
    mov     %r8, QUIC_DER_TLV_TAG(%rdx)
    mov     %r10, QUIC_DER_TLV_START(%rdx)
    mov     %r11, QUIC_DER_TLV_STOP(%rdx)
    xor     %eax, %eax
    ret
8:  mov     $QUIC_INVALID_ARGUMENT, %eax
    ret
END_FUNCTION quic_der_take

/* Borrow the aligned window through end as with DER_NEXT_LEGACY.
 * The 64-byte caller slot holds extent, cursor, output pointer, tag and TLV.
 */
.macro DER_TAKE_LEGACY slot
    sub     %rdi, %rsi
    jb      90f
    mov     %rsi, \slot(%rsp)
    mov     %rdi, (\slot + 16)(%rsp)
    mov     %rdx, (\slot + 24)(%rsp)
    mov     %rcx, (\slot + 32)(%rsp)
    mov     %rdi, %rax
    and     $7, %eax
    mov     %rax, (\slot + 8)(%rsp)
    sub     %rax, %rdi
    lea     (\slot + 32)(%rsp), %rsi
    lea     \slot(%rsp), %rdx
    lea     (\slot + 40)(%rsp), %rcx
    call    quic_der_take
    test    %rax, %rax
    jnz     90f
    mov     (\slot + 16)(%rsp), %rdi
    mov     (\slot + 24)(%rsp), %rdx
    mov     (\slot + 40)(%rsp), %r8
    mov     (\slot + 48)(%rsp), %r9
    mov     (\slot + 56)(%rsp), %rax
    add     %rdi, %r9
    add     %rdi, %rax
    mov     %r8, (%rdx)
    mov     %r9, 8(%rdx)
    mov     %rax, 16(%rdx)
    jmp     91f
90:  xor     %eax, %eax
91:
.endm

/* quic_bytes_is(p, n, q, m, equal) -> status.
 * The length and result words are aligned. Equal lengths use quic_equal's
 * full-span comparison with the original return address. */
LOCAL_FUNCTION quic_bytes_is
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    cmp     (%rcx), %rax
    jne     1f
    mov     %rsi, %rax
    mov     %rdx, %rsi
    mov     %rax, %rdx
    mov     %r8, %rcx
    xor     %eax, %eax
    jmp     quic_equal
1:  xor     %eax, %eax
    mov     %rax, (%r8)
    ret
END_FUNCTION quic_bytes_is

/* Pass the two length words and the result word in private caller storage. */
.macro BYTES_IS slot
    mov     %rsi, \slot(%rsp)
    mov     %rcx, (\slot + 8)(%rsp)
    lea     \slot(%rsp), %rsi
    lea     (\slot + 8)(%rsp), %rcx
    lea     (\slot + 16)(%rsp), %r8
    call    quic_bytes_is
    mov     (\slot + 16)(%rsp), %rax
.endm

/* quic_der_digits(p, n, number) -> status.
 * n points to the accessible byte count. number receives the decimal word
 * or the all-ones word for malformed input. Status is always zero.
 */
LOCAL_FUNCTION quic_der_digits
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    xor     %eax, %eax
1:  test    %rsi, %rsi
    jz      2f
    movzbl  (%rdi), %ecx
    sub     $48, %rcx
    cmp     $9, %rcx
    ja      8f
    lea     (%rax,%rax,4), %rax
    lea     (%rcx,%rax,2), %rax
    add     $1, %rdi
    sub     $1, %rsi
    jmp     1b
8:  mov     $-1, %rax
2:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_der_digits

/* quic_der_time(base, tlv, outcome) -> status. The aligned input
 * window contains the content at tlv.start through tlv.stop (exclusive).
 * The two output words are validity and signed Unix seconds. */
LOCAL_FUNCTION quic_der_time
    ENTER   32
    mov     %rdx, 64(%rsp)
    mov     (%rsi), %r13
    mov     8(%rsi), %rax
    mov     16(%rsi), %rdx
    lea     (%rdi,%rax), %rbx
    sub     %rax, %rdx
    cmp     $23, %r13
    je      1f
    cmp     $24, %r13
    jne     8f
    cmp     $15, %rdx
    jne     8f
    mov     $4, %ebp
    jmp     2f
1:  cmp     $13, %rdx
    jne     8f
    mov     $2, %ebp
2:  cmpb    $90, -1(%rbx,%rdx)
    jne     8f
    lea     16(%rsp), %r12
    /* Stage the year and five two-digit fields in order. */
3:  movw    (%rbx), %ax
    movw    %ax, 8(%rsp)
    cmp     $4, %rbp
    jne     4f
    movw    2(%rbx), %ax
    movw    %ax, 10(%rsp)
4:  mov     %rbp, (%rsp)
    lea     8(%rsp), %rdi
    mov     %rsp, %rsi
    mov     %r12, %rdx
    call    quic_der_digits
    add     %rbp, %rbx
    mov     $2, %ebp
    add     $8, %r12
    lea     64(%rsp), %rax
    cmp     %rax, %r12
    jne     3b
    mov     16(%rsp), %rbp
    cmp     $-1, %rbp
    je      8f
    cmp     $23, %r13
    jne     5f
    cmp     $50, %rbp
    jae     6f
    add     $100, %rbp
6:  add     $1900, %rbp
5:  test    %rbp, %rbp
    jz      8f
    mov     24(%rsp), %r12
    mov     32(%rsp), %r13
    lea     -1(%r12), %rax
    cmp     $11, %rax
    ja      8f
    test    %r13, %r13
    jz      8f
    cmp     $2, %r12
    je      6f
    mov     %r12, %rax
    shr     $3, %rax
    xor     %r12, %rax
    and     $1, %eax
    add     $30, %eax
    jmp     7f
6:  mov     %rbp, %rax
    xor     %edx, %edx
    mov     $100, %ecx
    div     %rcx
    test    %rdx, %rdx
    cmovne  %rbp, %rax
    test    $3, %eax
    sete    %al
    movzbl  %al, %eax
    add     $28, %eax
7:  cmp     %rax, %r13
    ja      8f
    mov     40(%rsp), %rax
    mov     48(%rsp), %rdx
    mov     56(%rsp), %rcx
    cmp     $23, %rax
    ja      8f
    cmp     $59, %rdx
    ja      8f
    cmp     $59, %rcx
    ja      8f
    imul    $3600, %rax, %rax
    imul    $60, %rdx, %rdx
    add     %rdx, %rax
    add     %rcx, %rax
    mov     %rax, X23(%rsp)
    /* Days from 1970-01-01 (H. Hinnant's days_from_civil), for years 1 and later. */
    cmp     $2, %r12
    ja      4f
    dec     %rbp                            /* y */
4:  mov     %rbp, %rax
    xor     %edx, %edx
    mov     $400, %ecx
    div     %rcx
    mov     %rax, %r8                       /* era */
    mov     %rdx, %r9                       /* yoe */
    lea     9(%r12), %rax
    xor     %edx, %edx
    mov     $12, %ecx
    div     %rcx                            /* rdx: mp = (m + 9) mod 12 */
    imul    $153, %rdx, %rax
    add     $2, %rax
    xor     %edx, %edx
    mov     $5, %ecx
    div     %rcx
    add     %r13, %rax
    dec     %rax                            /* doy */
    mov     %rax, %r10
    imul    $365, %r9, %r11
    mov     %r9, %rax
    shr     $2, %rax
    add     %rax, %r11
    mov     %r9, %rax
    xor     %edx, %edx
    mov     $100, %ecx
    div     %rcx
    sub     %rax, %r11
    add     %r10, %r11                      /* doe */
    imul    $146097, %r8, %rax
    add     %r11, %rax
    sub     $719468, %rax                   /* days, signed */
    imul    $86400, %rax, %rax
    add     X23(%rsp), %rax
    mov     $1, %ecx
    jmp     9f
8:  xor     %ecx, %ecx
    xor     %eax, %eax
9:  mov     64(%rsp), %rdx
    mov     %rcx, (%rdx)
    mov     %rax, 8(%rdx)
    xor     %eax, %eax
    LEAVE   32
END_FUNCTION quic_der_time
.space 144  /* retain the placement of downstream linked functions */

/* Convert the decoder offsets to the aligned base. Reuse the expired
 * extent for the time result and keep the following cursor at +24. */
.macro DER_VALID_TIME slot
    sub     %rdi, %rsi
    jb      8f
    mov     %rsi, \slot(%rsp)
    mov     %rdi, %rax
    and     $(7), %eax
    mov     %rax, (\slot + 8)(%rsp)
    sub     %rax, %rdi
    mov     %rdi, (\slot + 16)(%rsp)
    lea     \slot(%rsp), %rsi
    lea     (\slot + 32)(%rsp), %rdx
    call    quic_der_next
    test    %rax, %rax
    jnz     8f
    mov     (\slot + 8)(%rsp), %rax
    mov     (\slot + 16)(%rsp), %rdi
    add     %rax, (\slot + 40)(%rsp)
    add     %rax, (\slot + 48)(%rsp)
    mov     (\slot + 48)(%rsp), %rax
    add     %rdi, %rax
    mov     %rax, (\slot + 24)(%rsp)
    lea     (\slot + 32)(%rsp), %rsi
    lea     \slot(%rsp), %rdx
    call    quic_der_time
    cmpq    $(0), \slot(%rsp)
    je      8f
    mov     (\slot + 8)(%rsp), %rax
.endm

/* ---------------------------------------------------------------- ECDSA signatures in DER */

/*
 * quic_der_int_get(input, bounds, next, magnitude) -> status.
 * Bounds words are input count, start offset, next capacity and magnitude capacity.
 * A zero next offset reports invalid DER. Validate all fields before publication.
 */
LOCAL_FUNCTION quic_der_int_get
    cmpq    $8, 16(%rsi)
    jb      9f
    cmpq    $32, 24(%rsi)
    jb      9f
    mov     8(%rsi), %r8
    mov     (%rsi), %r9
    cmp     %r9, %r8
    ja      8f
    sub     %r8, %r9
    cmp     $3, %r9
    jb      8f
    add     %r8, %rdi
    cmpb    $2, (%rdi)
    jne     8f
    movzbl  1(%rdi), %r10d
    test    %r10, %r10
    jz      8f
    cmp     $33, %r10
    ja      8f
    sub     $2, %r9
    cmp     %r9, %r10
    ja      8f
    add     $2, %rdi
    movzbl  (%rdi), %r11d
    cmp     $128, %r11
    jae     8f
    test    %r11, %r11
    jnz     1f
    cmp     $1, %r10
    je      8f
    movzbl  1(%rdi), %r11d
    cmp     $128, %r11
    jb      8f
    jmp     2f
1:  cmp     $32, %r10
    ja      8f
2:  lea     2(%r8,%r10), %rax
    mov     %rax, (%rdx)
    cmp     $33, %r10
    jne     3f
    inc     %rdi
    dec     %r10
3:  mov     $32, %r9d
    sub     %r10, %r9
    jz      5f
4:  movb    $0, (%rcx)
    inc     %rcx
    dec     %r9
    jnz     4b
5:  movzbl  (%rdi), %eax
    movb    %al, (%rcx)
    inc     %rdi
    inc     %rcx
    dec     %r10
    jnz     5b
    xor     %eax, %eax
    ret
8:  movq    $0, (%rdx)
    xor     %eax, %eax
    ret
9:  mov     $1, %eax
    ret
END_FUNCTION quic_der_int_get

/* input, bounds (count, found capacity, signature capacity), found, signature */
LOCAL_FUNCTION quic_der_sig_get
    sub     $72, %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    cmpq    $8, 8(%rsi)
    jb      7f
    cmpq    $64, 16(%rsi)
    jb      7f
    mov     %rdi, 40(%rsp)
    mov     %rdx, 48(%rsp)
    mov     %rcx, 56(%rsp)
    mov     (%rsi), %r8
    cmp     $8, %r8
    jb      8f
    cmp     $72, %r8
    ja      8f
    cmpb    $0x30, (%rdi)
    jne     8f
    movzbl  1(%rdi), %eax
    lea     -2(%r8), %r9
    cmp     %r9, %rax
    jne     8f
    mov     %r8, (%rsp)
    movq    $2, 8(%rsp)
    movq    $8, 16(%rsp)
    movq    $32, 24(%rsp)
    mov     %rsp, %rsi
    lea     32(%rsp), %rdx
    call    quic_der_int_get
    mov     32(%rsp), %rax
    test    %rax, %rax
    jz      8f
    mov     %rax, 8(%rsp)
    mov     40(%rsp), %rdi
    mov     %rsp, %rsi
    lea     32(%rsp), %rdx
    mov     56(%rsp), %rcx
    add     $32, %rcx
    call    quic_der_int_get
    mov     32(%rsp), %rax
    cmp     (%rsp), %rax
    jne     8f
    mov     $1, %eax
    jmp     9f
7:  mov     $1, %eax
    jmp     6f
8:  xor     %eax, %eax
9:  mov     48(%rsp), %rdx
    mov     %rax, (%rdx)
    xor     %eax, %eax
6:  UNWIND_BEGIN_EPILOGUE
    add     $72, %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_der_sig_get

/* Stage a possibly unaligned wire slice for the aligned DER reader. */
.set DER_SIG_WIRE_LOCALS, 96
.macro DER_SIG_GET_WIRE reject, offset
    cmp     $(8), %rsi
    jb      \reject
    cmp     $(72), %rsi
    ja      \reject
    mov     %rsi, \offset(%rsp)
    movq    $(8), (\offset + 8)(%rsp)
    movq    $(64), (\offset + 16)(%rsp)
    xor     %r8d, %r8d
1:  movzbl  (%rdi,%r8), %r9d
    movb    %r9b, (\offset + 24)(%rsp,%r8)
    inc     %r8
    cmp     %rsi, %r8
    jb      1b
    lea     (\offset + 24)(%rsp), %rdi
    lea     \offset(%rsp), %rsi
    call    quic_der_sig_get
.endm

/* quic_der_int_put(src, dst, written) -> status. The three extents are 32, 35 and 8 bytes. */
LOCAL_FUNCTION quic_der_int_put
    UNWIND_END_PROLOGUE
    mov     $32, %ecx
1:  movzbl  (%rdi), %eax
    cmp     $1, %ecx
    je      2f
    test    %eax, %eax
    jne     2f
    add     $1, %rdi
    sub     $1, %ecx
    jmp     1b
2:  mov     $2, %r8d
    mov     %r8b, (%rsi)
    mov     %ecx, %r8d
    mov     %rsi, %r9
    add     $2, %rsi
    cmp     $128, %eax
    jb      3f
    movb    $0, (%rsi)
    add     $1, %rsi
    add     $1, %r8d
3:  mov     %r8b, 1(%r9)
    add     $2, %r8
    mov     %r8, (%rdx)
4:  movzbl  (%rdi), %eax
    mov     %al, (%rsi)
    add     $1, %rdi
    add     $1, %rsi
    sub     $1, %ecx
    jne     4b
    xor     %eax, %eax
    ret
END_FUNCTION quic_der_int_put

/* quic_der_sig_put(src, dst, written) -> status. The extents are 64, 72 and 8 bytes. */
LOCAL_FUNCTION quic_der_sig_put
    sub     $(40), %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    add     $2, %rsi
    lea     24(%rsp), %rdx
    call    quic_der_int_put
    mov     0(%rsp), %rdi
    add     $32, %rdi
    mov     8(%rsp), %rsi
    mov     24(%rsp), %rax
    lea     2(%rsi,%rax), %rsi
    lea     32(%rsp), %rdx
    call    quic_der_int_put
    mov     24(%rsp), %rax
    add     32(%rsp), %rax
    mov     8(%rsp), %rsi
    movb    $0x30, 0(%rsi)
    movb    %al, 1(%rsi)
    add     $2, %rax
    mov     16(%rsp), %rdx
    mov     %rax, 0(%rdx)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(40), %rsp
    UNWIND_FREE 40
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_der_sig_put

/*
 * quic_low_s(s): normalize the 32-byte big-endian signature scalar in
 * place, returning QUIC_INVALID_ARGUMENT for zero or s >= n.
 */
LOCAL_FUNCTION quic_low_s
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    mov     16(%rdi), %rdx
    mov     24(%rdi), %rsi
    bswap   %rax
    bswap   %rcx
    bswap   %rdx
    bswap   %rsi
    mov     %rax, %r8
    or      %rcx, %r8
    or      %rdx, %r8
    or      %rsi, %r8
    jz      8f
    /* n / 2 = 7FFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF 5D576E73 57A4501D DFE92F46 681B20A0 */
    movabs  $0x7FFFFFFFFFFFFFFF, %r8
    cmp     %r8, %rax
    ja      1f
    jb      9f
    cmp     $-1, %rcx
    jb      9f
    movabs  $0x5D576E7357A4501D, %r8
    cmp     %r8, %rdx
    ja      1f
    jb      9f
    movabs  $0xDFE92F46681B20A0, %r8
    cmp     %r8, %rsi
    jbe     9f
1:  /* s = n - s, with n = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFE BAAEDCE6 AF48A03B BFD25E8C D0364141 */
    movabs  $0xBFD25E8CD0364141, %r8
    movabs  $0xBAAEDCE6AF48A03B, %r9
    mov     $-2, %r10
    mov     $-1, %r11
    sub     %rsi, %r8
    sbb     %rdx, %r9
    sbb     %rcx, %r10
    sbb     %rax, %r11
    jb      8f
    mov     %r11, %rax
    or      %r10, %rax
    or      %r9, %rax
    or      %r8, %rax
    jz      8f
    bswap   %r11
    bswap   %r10
    bswap   %r9
    bswap   %r8
    mov     %r11, (%rdi)
    mov     %r10, 8(%rdi)
    mov     %r9, 16(%rdi)
    mov     %r8, 24(%rdi)
9:  xor     %eax, %eax
    ret
8:  mov     $QUIC_INVALID_ARGUMENT, %eax
    ret
END_FUNCTION quic_low_s

/* ---------------------------------------------------------------- Peer certificates */

/* The work area of quic_cert_check: CW_SIZE bytes at a multiple of 8. */
.set CW_TBS, 0                          /* ByteList: 24 + QUIC_CERT_MAX */
.set CW_MSG, 2072                       /* ByteList: 24 + 128 */
.set CW_HASH, 2224
.set CW_SIG, 2256
.set CW_KEY, 2320                       /* 72 bytes */
.set CW_VALID, 2392
.set CW_CTX, 2400                       /* the fields below */
.set CW_SIZE, 2624

/* Fields of the context of one check, at CW_CTX. */
.set X_TLV, 0                           /* tag, start, end */
.set X_TBS, 24                          /* the tbsCertificate element */
.set X_TBS_END, 32
.set X_SIG, 40                          /* the signature bytes */
.set X_SIG_LEN, 48
.set X_SIGALG, 56                       /* QUIC_CERT_P256 or QUIC_CERT_ED25519 */
.set X_SPKI, 64                         /* the SubjectPublicKeyInfo element */
.set X_SPKI_END, 72
.set X_KIND, 80                         /* the key of the certificate */
.set X_KEYP, 88
.set X_EXT, 96                          /* the value of the libp2p extension, or 0 */
.set X_EXT_END, 104
.set X_POS, 112                         /* the tbsCertificate content */
.set X_END, 120
.set X_TLV2, 128                        /* tag, start, end */
.set X_HOST_TYPE, 152
.set X_HOST_DATA, 160
.set X_HOST_LEN, 168
.set X_PROTO, 176                       /* the PublicKey protobuf */
.set X_PROTO_LEN, 184
.set X_HSIG, 192                        /* the host key signature */
.set X_HSIG_LEN, 200
.set X_HOST_KIND, 208                   /* SPKI result for an ECDSA host key */
.set X_SIZE, 224

/*
 * quic_cert_alg(content, n, kind) writes the signature-algorithm kind, or
 * zero on rejection, and returns status zero. n points to the accessible
 * extent of the aligned AlgorithmIdentifier contents.
 */
LOCAL_FUNCTION quic_cert_alg
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    xor     %eax, %eax
    cmp     $10, %rcx
    jne     7f
    movabs  $0x043dce48862a0806, %r8
    cmp     %r8, (%rdi)
    jne     9f
    cmpw    $0x0203, 8(%rdi)
    jne     9f
    mov     $QUIC_CERT_P256, %eax
    jmp     9f
7:  cmp     $5, %rcx
    jne     9f
    cmpl    $0x652b0306, (%rdi)
    jne     9f
    cmpb    $0x70, 4(%rdi)
    jne     9f
    mov     $QUIC_CERT_ED25519, %eax
9:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_cert_alg

/*
 * quic_cert_spki(content, n, kind) recognizes canonical SubjectPublicKeyInfo
 * contents. The two fixed DER prefixes include the BIT STRING header and
 * unused-bit count. P-256 also requires the uncompressed marker. The verifier
 * checks the remaining public key bytes. Write zero for unsupported input.
 */
LOCAL_FUNCTION quic_cert_spki
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    xor     %eax, %eax
    cmp     $89, %rcx
    jne     7f
    movabs  $0xce48862a07061330, %r8
    cmp     %r8, (%rdi)
    jne     9f
    movabs  $0x48862a080601023d, %r8
    cmp     %r8, 8(%rdi)
    jne     9f
    movabs  $0x0042030701033dce, %r8
    cmp     %r8, 16(%rdi)
    jne     9f
    cmpb    $4, 24(%rdi)
    jne     9f
    mov     $QUIC_CERT_P256, %eax
    jmp     9f
7:  cmp     $42, %rcx
    jne     9f
    movabs  $0x0370652b03060530, %r8
    cmp     %r8, (%rdi)
    jne     9f
    cmpw    $33, 8(%rdi)
    jne     9f
    mov     $QUIC_CERT_ED25519, %eax
9:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_cert_spki

/*
 * quic_peer_id_ok() -> 1 when the peer ID the dialer named is the multihash of
 * the peer's host key: identity for a protobuf of at most 42 bytes, else
 * SHA-256 (libp2p peer IDs). rbp the TLS block. r12 the key length, r13 the ID length.
 */
.set PI_LIST, 0                         /* ByteList: 24 + 128 */
.set PI_ID, 158                         /* 2-byte prefix, then aligned payload */
.set PI_FRAME, 208
LOCAL_FUNCTION quic_peer_id_ok
    ENTER   COPY_LOCALS + 32, PI_FRAME
    mov     (T_PEER + QUIC_CI_HOST_LEN)(%rbp), %r12
    cmp     $42, %r12
    ja      1f
    movb    $0, (32 + PI_ID)(%rsp)
    movb    %r12b, (32 + PI_ID + 1)(%rsp)
    lea     (32 + PI_ID + 2)(%rsp), %rdi
    lea     (T_PEER + QUIC_CI_HOST)(%rbp), %rsi
    mov     %r12, %rdx
    COPY_BYTES 0, PI_FRAME
    lea     2(%r12), %r13
    jmp     2f
1:  BYTELIST %rsp, (32 + PI_LIST), 152, %r12
    lea     (32 + PI_LIST + 24)(%rsp), %rdi
    lea     (T_PEER + QUIC_CI_HOST)(%rbp), %rsi
    mov     %r12, %rdx
    COPY_BYTES 0, PI_FRAME
    movb    $0x12, (32 + PI_ID)(%rsp)
    movb    $0x20, (32 + PI_ID + 1)(%rsp)
    lea     (32 + PI_LIST)(%rsp), %rdi
    lea     (32 + PI_ID + 2)(%rsp), %rsi
    CALL_GLOBAL crypto_sha256
    mov     $34, %r13d
2:  lea     (32 + PI_ID)(%rsp), %rdi
    mov     %r13, %rsi
    lea     T_PID(%rbp), %rdx
    mov     T_PID_LEN(%rbp), %rcx
    BYTES_IS (32 + PI_FRAME + COPY_LOCALS)
    LEAVE   COPY_LOCALS + 32, PI_FRAME
END_FUNCTION quic_peer_id_ok
.space 368  /* retain downstream linked placements */

/* X_TLV2 bounds a validated outer SEQUENCE. Stage up to 89 bytes in
 * CW_TBS, before or after self-signature verification uses that workspace.
 * Reuse the consumed tag slot for the independent content length. */
.macro READ_SPKI kind
    mov     (X_TLV2 + 8)(%r13), %r8
    mov     (X_TLV2 + 16)(%r13), %rcx
    sub     %r8, %rcx
    lea     -1(%rcx), %rax
    cmp     $88, %rax
    ja      8f
    mov     %rcx, X_TLV2(%r13)
    mov     %r8, %rsi
    mov     %r12, %rdi
    rep movsb
    mov     %r12, %rdi
    lea     X_TLV2(%r13), %rsi
    lea     \kind(%r13), %rdx
    call    quic_cert_spki
    test    %rax, %rax
    jnz     8f
    mov     \kind(%r13), %rax
.endm

/*
 * quic_ext_understood(oid, n, understood) writes a u64 flag for the six
 * critical extension OIDs in the local policy (2.5.29.14, 15, 17, 19, 35,
 * 37) and returns status 0. All three buffers start at 8-byte aligned
 * addresses. n points to the independently accessible u64 OID extent.
 */
LOCAL_FUNCTION quic_ext_understood
    UNWIND_END_PROLOGUE
    cmpq    $3, (%rsi)
    jne     8f
    cmpb    $0x55, (%rdi)
    jne     8f
    cmpb    $0x1D, 1(%rdi)
    jne     8f
    movzbl  2(%rdi), %ecx
    cmp     $0x25, %ecx
    ja      8f
    mov     $1, %eax
    shl     %cl, %rax
    movabs  $((1 << 0x0E) | (1 << 0x0F) | (1 << 0x11) | (1 << 0x13) | (1 << 0x23) | (1 << 0x25)), %r8
    and     %r8, %rax
    setnz   %al
    movzbl  %al, %eax
    jmp     9f
8:  xor     %eax, %eax
9:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION quic_ext_understood

/*
 * quic_cert_exts(base, span, outcome) -> status. The span holds count
 * and offset in an aligned input window. Return found, start and stop,
 * relative to the DER cursor. Invalid input clears all three words.
 *
 * Local storage after saves and spills holds 96 bytes for DER calls,
 * the result and the critical OID check, then 292 (offset,length) pairs
 * of u16. Each complete Extension occupies at least seven bytes of
 * the 2048-byte certificate. The window offset is at most seven.
 */
.macro EXT_READ limit
    mov     \limit, %rax
    sub     %rbp, %rax
    mov     %rax, 32(%rsp)
    mov     %rbp, 40(%rsp)
    mov     %rbx, %rdi
    lea     32(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    quic_der_next
    test    %rax, %rax
    jnz     80f
    mov     48(%rsp), %rcx
    mov     56(%rsp), %r8
    mov     64(%rsp), %r9
    add     %rbp, %r8
    add     %rbp, %r9
.endm

LOCAL_FUNCTION quic_cert_exts
    ENTER   1264
    mov     %rdi, %rbx
    mov     %rdx, %r14
    mov     (%rsi), %r12
    mov     8(%rsi), %rbp
    mov     %rbp, 72(%rsp)
    movq    $0, 80(%rsp)
    movq    $0, 88(%rsp)
    add     %rbp, %r12
    lea     128(%rsp), %r15
    EXT_READ %r12
    cmp     $0x30, %rcx
    jne     80f
    cmp     %r12, %r9
    jne     80f
    mov     %r8, %rbp
10: cmp     %r12, %rbp
    je      70f
    EXT_READ %r12
    cmp     $0x30, %rcx
    jne     80f
    mov     %r9, %r13
    mov     %r8, %rbp
    EXT_READ %r13
    cmp     $6, %rcx
    jne     80f
    mov     %r8, (%rsp)
    mov     %r9, %rbp
    sub     %r8, %r9
    jz      80f
    mov     %r9, 8(%rsp)
    /* Minimal base-128 subidentifiers, ending at an octet boundary. */
    mov     %r8, %rax
    xor     %ecx, %ecx
    xor     %edx, %edx
20: movzbq  (%rbx,%rax), %r10
    test    $128, %ecx
    jnz     21f
    cmp     $128, %r10
    je      80f
21: shl     $8, %rdx
    or      %r10, %rdx
    mov     %r10, %rcx
    inc     %rax
    cmp     %rbp, %rax
    jb      20b
    test    $128, %ecx
    jnz     80f
    mov     %rdx, 24(%rsp)
    /* Reject any repeated identifier, including noncritical ones. */
    lea     128(%rsp), %rax
30: cmp     %r15, %rax
    je      40f
    movzwq  (%rax), %rcx
    movzwq  2(%rax), %rdx
    add     $4, %rax
    cmp     %r9, %rdx
    jne     30b
    add     %rbx, %rcx
    lea     (%rbx,%r8), %rdx
    xor     %esi, %esi
31: movzbq  (%rcx,%rsi), %r10
    movzbq  (%rdx,%rsi), %r11
    cmp     %r10, %r11
    jne     30b
    inc     %rsi
    cmp     %r9, %rsi
    jb      31b
    jmp     80f
40: movq    $0, 16(%rsp)
    EXT_READ %r13
    cmp     $1, %rcx
    jne     50f
    mov     %r9, %rax
    sub     %r8, %rax
    cmp     $1, %rax
    jne     80f
    cmpb    $255, (%rbx,%r8)
    jne     80f
    movq    $1, 16(%rsp)
    mov     %r9, %rbp
    EXT_READ %r13
50: cmp     $4, %rcx
    jne     80f
    cmp     %r13, %r9
    jne     80f
    mov     (%rsp), %r10
    mov     8(%rsp), %r11
    mov     %r10w, (%r15)
    mov     %r11w, 2(%r15)
    add     $4, %r15
    cmp     $10, %r11
    jne     60f
    movabs  $0x01040183a25a0101, %rax
    cmp     %rax, 24(%rsp)
    jne     60f
    cmpb    $0x2b, (%rbx,%r10)
    jne     60f
    cmpb    $6, 1(%rbx,%r10)
    jne     60f
    sub     72(%rsp), %r8
    sub     72(%rsp), %r9
    mov     %r8, 80(%rsp)
    mov     %r9, 88(%rsp)
    jmp     65f
60: cmpq    $0, 16(%rsp)
    je      65f
    cmp     $3, %r11
    jne     80f
    add     %rbx, %r10
    movzbq  (%r10), %rax
    movzbq  1(%r10), %rcx
    movzbq  2(%r10), %rdx
    mov     %al, 96(%rsp)
    mov     %cl, 97(%rsp)
    mov     %dl, 98(%rsp)
    mov     %r11, 104(%rsp)
    lea     96(%rsp), %rdi
    lea     104(%rsp), %rsi
    lea     112(%rsp), %rdx
    call    quic_ext_understood
    test    %rax, %rax
    jnz     80f
    cmpq    $0, 112(%rsp)
    je      80f
65: mov     %r13, %rbp
    jmp     10b
70: mov     80(%rsp), %r8
    mov     88(%rsp), %r9
    test    %r8, %r8
    jz      80f
    mov     $1, %ecx
    jmp     90f
80: xor     %ecx, %ecx
    xor     %r8d, %r8d
    xor     %r9d, %r9d
90: mov     %rcx, (%r14)
    mov     %r8, 8(%r14)
    mov     %r9, 16(%r14)
    xor     %eax, %eax
    LEAVE   1264
END_FUNCTION quic_cert_exts
.space 48  /* retain downstream linked placements */

/* quic_pb_key(p, n, out): canonical Type then Data, with one-byte varints.
 * The caller supplies the readable span extent in *n.
 * Output stores a type, an offset from p, and a Data length. Leaf.
 */
LOCAL_FUNCTION quic_pb_key
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    cmp     $4, %rsi
    jb      8f
    movzbl  (%rdi), %eax
    cmp     $0x08, %eax
    jne     8f
    movzbl  1(%rdi), %ecx
    cmp     $128, %ecx
    jae     8f
    movzbl  2(%rdi), %eax
    cmp     $0x12, %eax
    jne     8f
    movzbl  3(%rdi), %r8d
    cmp     $128, %r8d
    jae     8f
    sub     $4, %rsi
    cmp     %r8, %rsi
    jne     8f
    mov     %rcx, QUIC_PB_KEY_TYPE(%rdx)
    movq    $4, QUIC_PB_KEY_DATA_OFFSET(%rdx)
    mov     %r8, QUIC_PB_KEY_DATA_LEN(%rdx)
    xor     %eax, %eax
    ret
8:  mov     $QUIC_INVALID_ARGUMENT, %eax
    ret
END_FUNCTION quic_pb_key

/*
 * quic_cert_selfsig() -> 1 when the signature of the certificate verifies
 * with its own key: ECDSA P-256 over the SHA-256 of tbsCertificate, or
 * Ed25519 over tbsCertificate. r12 the work area, r13 the context; rbx the length.
 */
LOCAL_FUNCTION quic_cert_selfsig
    ENTER   (COPY_LOCALS + DER_SIG_WIRE_LOCALS)
    mov     X_TBS(%r13), %rsi
    mov     X_TBS_END(%r13), %rbx
    sub     %rsi, %rbx
    BYTELIST %r12, CW_TBS, (QUIC_BL_FIXED + QUIC_CERT_MAX), %rbx
    lea     (CW_TBS + QUIC_BL_FIXED)(%r12), %rdi
    mov     %rbx, %rdx
    COPY_BYTES 0
    cmpq    $QUIC_CERT_ED25519, X_KIND(%r13)
    jne     1f
    cmpq    $64, X_SIG_LEN(%r13)
    jne     8f
    lea     CW_SIG(%r12), %rdi
    mov     X_SIG(%r13), %rsi
    mov     $64, %edx
    COPY_BYTES 0
    lea     CW_KEY(%r12), %rdi
    mov     X_KEYP(%r13), %rsi
    mov     $32, %edx
    COPY_BYTES 0
    lea     CW_KEY(%r12), %rdi
    lea     CW_TBS(%r12), %rsi
    lea     CW_SIG(%r12), %rdx
    lea     CW_VALID(%r12), %rcx
    CALL_GLOBAL crypto_ed25519_verify
    jmp     2f
1:  mov     X_SIG(%r13), %rdi
    mov     X_SIG_LEN(%r13), %rsi
    lea     CW_VALID(%r12), %rdx
    lea     CW_SIG(%r12), %rcx
    DER_SIG_GET_WIRE 8f, (32 + COPY_LOCALS)
    test    %rax, %rax
    jnz     8f
    cmpq    $0, CW_VALID(%r12)
    je      8f
    lea     CW_TBS(%r12), %rdi
    lea     CW_HASH(%r12), %rsi
    CALL_GLOBAL crypto_sha256
    lea     CW_KEY(%r12), %rdi
    mov     X_KEYP(%r13), %rsi
    mov     $65, %edx
    COPY_BYTES 0
    lea     CW_KEY(%r12), %rdi
    lea     CW_HASH(%r12), %rsi
    lea     CW_SIG(%r12), %rdx
    lea     CW_VALID(%r12), %rcx
    CALL_GLOBAL crypto_p256_verify
2:  test    %rax, %rax
    jnz     8f
    mov     CW_VALID(%r12), %rax
    jmp     9f
8:  xor     %eax, %eax
9:  LEAVE   (COPY_LOCALS + DER_SIG_WIRE_LOCALS)
END_FUNCTION quic_cert_selfsig

/*
 * quic_host_verify() -> 1 when the SignedKey of the libp2p extension holds a
 * PublicKey of type Ed25519, Secp256k1 or ECDSA (P-256), and its signature of
 * "libp2p-tls-handshake:" || the SubjectPublicKeyInfo of the certificate
 * verifies with that key: Ed25519 over the message; ECDSA over its SHA-256,
 * in DER, a secp256k1 s above n / 2 taken as n - s. r12 the work area,
 * r13 the context. rbx the SignedKey end, rbp the message length, X23 the SPKI length.
 */
LOCAL_FUNCTION quic_host_verify
    ENTER   ((COPY_LOCALS + 64) + DER_SIG_WIRE_LOCALS)
    mov     X_EXT(%r13), %rdi
    mov     X_EXT_END(%r13), %rsi
    lea     X_TLV(%r13), %rdx
    mov     $0x30, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    cmp     X_EXT_END(%r13), %rax
    jne     8f
    mov     (X_TLV + 8)(%r13), %rdi
    mov     (X_TLV + 16)(%r13), %rbx
    mov     %rbx, %rsi
    lea     X_TLV2(%r13), %rdx
    mov     $0x04, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    test    %rax, %rax
    jz      8f
    mov     %rax, %rbp
    mov     (X_TLV2 + 8)(%r13), %rax
    mov     (X_TLV2 + 16)(%r13), %rcx
    sub     %rax, %rcx
    mov     %rax, X_PROTO(%r13)
    mov     %rcx, X_PROTO_LEN(%r13)
    cmp     $QUIC_HOST_MAX, %rcx
    ja      8f
    mov     %rbp, %rdi
    mov     %rbx, %rsi
    lea     X_TLV2(%r13), %rdx
    mov     $0x04, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    cmp     %rbx, %rax
    jne     8f
    mov     (X_TLV2 + 8)(%r13), %rax
    mov     (X_TLV2 + 16)(%r13), %rcx
    sub     %rax, %rcx
    mov     %rax, X_HSIG(%r13)
    mov     %rcx, X_HSIG_LEN(%r13)
    mov     X_PROTO(%r13), %rdi
    lea     X_PROTO_LEN(%r13), %rsi
    lea     X_HOST_TYPE(%r13), %rdx
    call    quic_pb_key
    test    %rax, %rax
    jnz     8f
    mov     X_PROTO(%r13), %rax
    add     %rax, X_HOST_DATA(%r13)
    /* The message: "libp2p-tls-handshake:" || SubjectPublicKeyInfo. */
    mov     X_SPKI_END(%r13), %rax
    sub     X_SPKI(%r13), %rax
    mov     %rax, X23(%rsp)
    lea     21(%rax), %rbp
    lea     CW_MSG(%r12), %rax
    BYTELIST %rax, 0, 152, %rbp
    lea     (CW_MSG + QUIC_BL_FIXED)(%r12), %rdi
    lea     415f(%rip), %rsi
    mov     $21, %edx
    COPY_BYTES 0
    mov     %rax, %rdi
    mov     X_SPKI(%r13), %rsi
    mov     X23(%rsp), %rdx
    COPY_BYTES 0
    cmpq    $QUIC_KEY_ED25519, X_HOST_TYPE(%r13)
    jne     1f
    cmpq    $32, X_HOST_LEN(%r13)
    jne     8f
    cmpq    $64, X_HSIG_LEN(%r13)
    jne     8f
    lea     CW_SIG(%r12), %rdi
    mov     X_HSIG(%r13), %rsi
    mov     $64, %edx
    COPY_BYTES 0
    lea     CW_KEY(%r12), %rdi
    mov     X_HOST_DATA(%r13), %rsi
    mov     $32, %edx
    COPY_BYTES 0
    lea     CW_KEY(%r12), %rdi
    lea     CW_MSG(%r12), %rsi
    lea     CW_SIG(%r12), %rdx
    lea     CW_VALID(%r12), %rcx
    CALL_GLOBAL crypto_ed25519_verify
    jmp     5f
1:  mov     X_HSIG(%r13), %rdi
    mov     X_HSIG_LEN(%r13), %rsi
    lea     CW_VALID(%r12), %rdx
    lea     CW_SIG(%r12), %rcx
    DER_SIG_GET_WIRE 8f, (32 + (COPY_LOCALS + 64))
    test    %rax, %rax
    jnz     8f
    cmpq    $0, CW_VALID(%r12)
    je      8f
    lea     CW_MSG(%r12), %rdi
    lea     CW_HASH(%r12), %rsi
    CALL_GLOBAL crypto_sha256
    cmpq    $QUIC_KEY_SECP256K1, X_HOST_TYPE(%r13)
    jne     2f
    cmpq    $33, X_HOST_LEN(%r13)
    jne     8f
    lea     (CW_SIG + 32)(%r12), %rdi
    call    quic_low_s
    test    %rax, %rax
    jne     8f
    lea     CW_KEY(%r12), %rdi
    mov     X_HOST_DATA(%r13), %rsi
    mov     $33, %edx
    COPY_BYTES 0
    lea     CW_KEY(%r12), %rdi
    lea     CW_HASH(%r12), %rsi
    lea     CW_SIG(%r12), %rdx
    lea     CW_VALID(%r12), %rcx
    CALL_GLOBAL crypto_secp256k1_verify
    jmp     5f
2:  cmpq    $QUIC_KEY_ECDSA, X_HOST_TYPE(%r13)
    jne     8f
    /* An ECDSA host key: a P-256 SubjectPublicKeyInfo, read with the SPKI steps. */
    mov     X_HOST_DATA(%r13), %rdi
    mov     X_HOST_LEN(%r13), %rsi
    add     %rdi, %rsi
    lea     X_TLV2(%r13), %rdx
    mov     $0x30, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    mov     X_HOST_DATA(%r13), %rcx
    add     X_HOST_LEN(%r13), %rcx
    cmp     %rcx, %rax
    jne     8f
    READ_SPKI X_HOST_KIND
    cmp     $QUIC_CERT_P256, %rax
    jne     8f
    lea     CW_KEY(%r12), %rdi
    lea     24(%r12), %rsi
    mov     $65, %edx
    COPY_BYTES 0
    lea     CW_KEY(%r12), %rdi
    lea     CW_HASH(%r12), %rsi
    lea     CW_SIG(%r12), %rdx
    lea     CW_VALID(%r12), %rcx
    CALL_GLOBAL crypto_p256_verify
5:  test    %rax, %rax
    jnz     8f
    mov     CW_VALID(%r12), %rax
    jmp     9f
8:  xor     %eax, %eax
9:  LEAVE   ((COPY_LOCALS + 64) + DER_SIG_WIRE_LOCALS)
END_FUNCTION quic_host_verify

/*
 * quic_cert_check(cert, len, now, info, work) -> QUIC_OK when the DER
 * certificate of len bytes meets the libp2p TLS spec at Unix time now, with
 * info filled; else QUIC_INVALID_CERT. work: CW_SIZE bytes at a multiple of 8.
 * rbx the certificate, rbp its end, X23 now, X24 info, r12 work, r13 the
 * context, X25 the position, X26 the tbsCertificate end.
 */
LOCAL_FUNCTION quic_cert_check
    ENTER   (COPY_LOCALS + 64)
    mov     %rdi, %rbx
    lea     (%rdi,%rsi), %rbp
    mov     %rdx, X23(%rsp)
    mov     %rcx, X24(%rsp)
    mov     %r8, %r12
    lea     CW_CTX(%r12), %r13
    cmp     $QUIC_CERT_MAX, %rsi
    ja      8f
    mov     %r13, %rdi
    mov     $X_SIZE, %esi
    ZERO_BYTES 0
    /* Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue } */
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    lea     X_TLV(%r13), %rdx
    mov     $0x30, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    cmp     %rbp, %rax
    jne     8f
    mov     (X_TLV + 8)(%r13), %rdi
    mov     %rdi, X_TBS(%r13)
    mov     %rbp, %rsi
    lea     X_TLV2(%r13), %rdx
    mov     $0x30, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    test    %rax, %rax
    jz      8f
    mov     %rax, X_TBS_END(%r13)
    mov     (X_TLV2 + 8)(%r13), %rcx        /* the tbsCertificate content */
    mov     (X_TLV2 + 16)(%r13), %rdx
    mov     %rcx, X_POS(%r13)
    mov     %rdx, X_END(%r13)
    mov     %rax, %rdi
    mov     %rbp, %rsi
    lea     X_TLV(%r13), %rdx
    mov     $0x30, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    test    %rax, %rax
    jz      8f
    mov     %rax, X25(%rsp)
    /* Stage the bounded DER contents in an aligned caller-owned extent. */
    mov     (X_TLV + 8)(%r13), %r8
    mov     (X_TLV + 16)(%r13), %rcx
    sub     %r8, %rcx
    cmp     $10, %rcx
    je      6f
    cmp     $5, %rcx
    jne     8f
6:  lea     X_TLV2(%r13), %rdi
    mov     %rcx, 16(%rdi)
    xor     %eax, %eax
7:  movb    (%r8,%rax), %r9b
    movb    %r9b, (%rdi,%rax)
    inc     %rax
    cmp     %rcx, %rax
    jb      7b
    lea     16(%rdi), %rsi
    lea     X_SIGALG(%r13), %rdx
    call    quic_cert_alg
    test    %rax, %rax
    jnz     8f
    cmpq    $0, X_SIGALG(%r13)
    je      8f
    mov     X25(%rsp), %rdi
    mov     %rbp, %rsi
    lea     X_TLV(%r13), %rdx
    mov     $0x03, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    cmp     %rbp, %rax
    jne     8f
    mov     (X_TLV + 8)(%r13), %rax
    mov     (X_TLV + 16)(%r13), %rcx
    cmp     %rcx, %rax
    jae     8f
    cmpb    $0, (%rax)
    jne     8f
    inc     %rax
    sub     %rax, %rcx
    mov     %rax, X_SIG(%r13)
    mov     %rcx, X_SIG_LEN(%r13)
    /* tbsCertificate */
    mov     X_POS(%r13), %rax
    mov     %rax, X25(%rsp)
    mov     X_END(%r13), %rax
    mov     %rax, X26(%rsp)
    mov     X25(%rsp), %rdi
    mov     X26(%rsp), %rsi
    lea     X_TLV(%r13), %rdx
    DER_NEXT_LEGACY (32 + COPY_LOCALS)
    test    %rax, %rax
    jz      8f
    cmpq    $0xA0, X_TLV(%r13)              /* version, optional */
    jne     1f
    mov     (X_TLV + 16)(%r13), %rax
    mov     %rax, X25(%rsp)
1:  mov     X25(%rsp), %rdi                 /* serialNumber */
    mov     X26(%rsp), %rsi
    lea     X_TLV(%r13), %rdx
    mov     $0x02, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    test    %rax, %rax
    jz      8f
    mov     %rax, %rdi                      /* signature */
    mov     X26(%rsp), %rsi
    lea     X_TLV(%r13), %rdx
    mov     $0x30, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    test    %rax, %rax
    jz      8f
    mov     %rax, %rdi                      /* issuer */
    mov     X26(%rsp), %rsi
    lea     X_TLV(%r13), %rdx
    mov     $0x30, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    test    %rax, %rax
    jz      8f
    mov     %rax, %rdi                      /* validity */
    mov     X26(%rsp), %rsi
    lea     X_TLV2(%r13), %rdx
    mov     $0x30, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    test    %rax, %rax
    jz      8f
    mov     %rax, X25(%rsp)
    mov     (X_TLV2 + 8)(%r13), %rdi
    mov     (X_TLV2 + 16)(%r13), %rsi
    DER_VALID_TIME (32 + COPY_LOCALS)
    cmp     %rax, X23(%rsp)                 /* not before */
    jl      8f
    mov     ((32 + COPY_LOCALS) + 24)(%rsp), %rdi
    mov     (X_TLV2 + 16)(%r13), %rsi
    DER_VALID_TIME (32 + COPY_LOCALS)
    mov     ((32 + COPY_LOCALS) + 24)(%rsp), %rdx
    cmp     (X_TLV2 + 16)(%r13), %rdx
    jne     8f
    cmp     X23(%rsp), %rax                 /* not after */
    jl      8f
    mov     X25(%rsp), %rdi                 /* subject */
    mov     X26(%rsp), %rsi
    lea     X_TLV(%r13), %rdx
    mov     $0x30, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    test    %rax, %rax
    jz      8f
    mov     %rax, X25(%rsp)
    mov     %rax, X_SPKI(%r13)              /* subjectPublicKeyInfo */
    mov     %rax, %rdi
    mov     X26(%rsp), %rsi
    lea     X_TLV2(%r13), %rdx
    mov     $0x30, %ecx
    DER_TAKE_LEGACY (32 + COPY_LOCALS)
    test    %rax, %rax
    jz      8f
    mov     %rax, X_SPKI_END(%r13)
    mov     %rax, X25(%rsp)
    READ_SPKI X_KIND
    test    %rax, %rax
    jz      8f
    mov     (X_TLV2 + 8)(%r13), %rcx
    lea     24(%rcx), %rdx
    add     $10, %rcx
    cmp     $QUIC_CERT_P256, %rax
    cmove   %rdx, %rcx
    mov     %rcx, X_KEYP(%r13)
    /* The extensions wrapper must be the final TBSCertificate field. */
    mov     X25(%rsp), %rdi
    mov     X26(%rsp), %rsi
    cmp     %rsi, %rdi
    jae     8f
    lea     X_TLV2(%r13), %rdx
    DER_NEXT_LEGACY (32 + COPY_LOCALS)
    test    %rax, %rax
    jz      8f
    mov     (X_TLV2 + 16)(%r13), %rax
    cmp     X26(%rsp), %rax
    jne     8f
    cmpq    $0xa3, X_TLV2(%r13)
    jne     8f
    mov     (X_TLV2 + 8)(%r13), %rdi
    mov     %rdi, %rcx
    sub     %rdi, %rax
    and     $7, %rcx
    mov     %rax, 32(%rsp)
    mov     %rcx, 40(%rsp)
    sub     %rcx, %rdi
    lea     32(%rsp), %rsi
    lea     X_TLV(%r13), %rdx
    call    quic_cert_exts
    test    %rax, %rax
    jnz     8f
    cmpq    $0, X_TLV(%r13)
    je      8f
    mov     (X_TLV2 + 8)(%r13), %rax
    mov     (X_TLV + 8)(%r13), %rcx
    mov     (X_TLV + 16)(%r13), %rdx
    add     %rax, %rcx
    add     %rax, %rdx
    mov     %rcx, X_EXT(%r13)
    mov     %rdx, X_EXT_END(%r13)
    mov     X_KIND(%r13), %rax
    cmp     X_SIGALG(%r13), %rax
    jne     8f
    call    quic_cert_selfsig
    test    %rax, %rax
    jz      8f
    call    quic_host_verify
    test    %rax, %rax
    jz      8f
    /* CertInfo */
    mov     X24(%rsp), %rdi
    add     $8, %rdi
    mov     $(QUIC_CI_FIXED - 8), %esi
    ZERO_BYTES 0
    mov     X24(%rsp), %rbx
    mov     X_KIND(%r13), %rax
    mov     %rax, QUIC_CI_KIND(%rbx)
    lea     QUIC_CI_KEY(%rbx), %rdi
    mov     X_KEYP(%r13), %rsi
    mov     $32, %edx
    cmp     $QUIC_CERT_P256, %rax
    jne     4f
    mov     $65, %edx
4:  COPY_BYTES 0
    mov     X_PROTO_LEN(%r13), %rdx
    mov     %rdx, QUIC_CI_HOST_LEN(%rbx)
    lea     QUIC_CI_HOST(%rbx), %rdi
    mov     X_PROTO(%r13), %rsi
    COPY_BYTES 0
    mov     $QUIC_OK, %eax
    jmp     9f
8:  mov     $QUIC_INVALID_CERT, %eax
9:  LEAVE   (COPY_LOCALS + 64)
END_FUNCTION quic_cert_check

/*
 * quic_cert_verify(cert, now, scratch, info) -> status: quic_cert_check of a
 * ByteList certificate at the Unix time at now. The scratch: its size,
 * then the work area.
 */
FUNCTION quic_cert_verify
    ENTER   0
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     $QUIC_BUFFER_TOO_SMALL, %eax
    cmpq    $QUIC_CERT_SCRATCH, (%r12)
    jb      9f
    cmpq    $QUIC_CI_FIXED, (%r13)
    jb      9f
    mov     QUIC_BL_OFFSET(%rbx), %rdi
    add     %rbx, %rdi
    mov     QUIC_BL_COUNT(%rbx), %rsi
    mov     (%rbp), %rdx
    mov     %r13, %rcx
    lea     8(%r12), %r8
    call    quic_cert_check
9:  LEAVE   0
END_FUNCTION quic_cert_verify

/* ---------------------------------------------------------------- Our certificate */

/*
 * quic_der_wrap(src, args; dst, written) -> status. Emit one canonical DER
 * header followed by the contents. The public offsets locate the byte windows
 * within their 8-byte aligned outer buffers. See QUIC_DER_WRAP_* in quic.inc.
 */
LOCAL_FUNCTION quic_der_wrap
    UNWIND_END_PROLOGUE
    add     QUIC_DER_WRAP_SRC_OFFSET(%rsi), %rdi
    add     QUIC_DER_WRAP_DST_OFFSET(%rsi), %rdx
    mov     QUIC_DER_WRAP_COUNT(%rsi), %r8
    movb    QUIC_DER_WRAP_TAG(%rsi), %r9b
    movb    %r9b, (%rdx)
    mov     %rdx, %r10
    inc     %rdx
    cmp     $128, %r8
    jb      1f
    cmp     $256, %r8
    jb      2f
    movb    $0x82, (%rdx)
    mov     %r8, %r9
    shr     $8, %r9
    movb    %r9b, 1(%rdx)
    add     $2, %rdx
    jmp     1f
2:  movb    $0x81, (%rdx)
    inc     %rdx
1:  movb    %r8b, (%rdx)
    inc     %rdx
    mov     %rdx, %rax
    sub     %r10, %rax
    add     %r8, %rax
    mov     %rax, (%rcx)
    test    %r8, %r8
    jz      4f
3:  movb    (%rdi), %r9b
    movb    %r9b, (%rdx)
    inc     %rdi
    inc     %rdx
    dec     %r8
    jnz     3b
4:  xor     %eax, %eax
    ret
END_FUNCTION quic_der_wrap

/*
 * quic_cert_build(): our self-signed certificate in ST_CERT (libp2p TLS
 * spec): the template of the spec's test vectors (version 3, a random
 * serial, ecdsa-with-SHA256, issuer and subject O=libp2p.io serialNumber=1,
 * valid from 1975 to 4096), the P-256 key of ST_CERT_PRIV, and the libp2p
 * extension: the host key protobuf and its signature of
 * "libp2p-tls-handshake:" || the SubjectPublicKeyInfo. The host signs with
 * Ed25519, or with secp256k1 ECDSA over SHA-256 in DER.
 * rbx area A, rbp area B, r12 length, r13 the key type, X23 the serial.
 */
.set CB_A, 0                            /* 512 bytes */
.set CB_B, 512                          /* 512 bytes */
.set CB_MSG, 1024                       /* ByteList: 24 + 112 */
.set CB_HASH, 1160
.set CB_SIG, 1192                       /* 64 bytes */
.set CB_DER, 1256                       /* 80 bytes */
.set CB_PUB, 1336                       /* 72 bytes */
.set CB_WRAP, 1408                      /* 32-byte DER arguments */
.set CB_WRAP_WRITTEN, 1440
.set CB_WRAP_CURSOR, 1448
.set CB_FRAME, 1456

/* Marshal one append and reconstruct the caller's cursor from the byte count. */
.macro CERT_DER_APPEND
    movb    %sil, (32 + CB_WRAP + QUIC_DER_WRAP_TAG)(%rsp)
    mov     %rcx, (32 + CB_WRAP + QUIC_DER_WRAP_COUNT)(%rsp)
    mov     %rdx, %r8
    and     $(7), %r8
    mov     %r8, (32 + CB_WRAP + QUIC_DER_WRAP_SRC_OFFSET)(%rsp)
    mov     %rdi, (32 + CB_WRAP_CURSOR)(%rsp)
    mov     %rdi, %r8
    and     $(7), %r8
    mov     %r8, (32 + CB_WRAP + QUIC_DER_WRAP_DST_OFFSET)(%rsp)
    mov     %rdx, %r8
    mov     %rdi, %rdx
    and     $(-8), %rdx
    mov     %r8, %rdi
    and     $(-8), %rdi
    lea     (32 + CB_WRAP)(%rsp), %rsi
    lea     (32 + CB_WRAP_WRITTEN)(%rsp), %rcx
    call    quic_der_wrap
    mov     (32 + CB_WRAP_WRITTEN)(%rsp), %rax
    add     (32 + CB_WRAP_CURSOR)(%rsp), %rax
.endm

LOCAL_FUNCTION quic_cert_build
    ENTER   COPY_LOCALS, CB_FRAME
    lea     (32 + CB_A)(%rsp), %rbx
    lea     (32 + CB_B)(%rsp), %rbp
    mov     (ST_CONFIG + QUIC_CFG_KEY_TYPE)(%r15), %r13
    lea     ST_CERT_PRIV(%r15), %rdi
    lea     (32 + CB_PUB)(%rsp), %rsi
    CALL_GLOBAL crypto_p256_public_key
    /* The message the host key signs: the prefix, then the SPKI. */
    mov     $112, %eax
    lea     (32 + CB_MSG)(%rsp), %rcx
    BYTELIST %rcx, 0, 136, %rax
    lea     (32 + CB_MSG + QUIC_BL_FIXED)(%rsp), %rdi
    lea     415f(%rip), %rsi
    mov     $21, %edx
    COPY_BYTES 0, CB_FRAME
    mov     %rax, %rdi
    lea     417f(%rip), %rsi
    mov     $26, %edx
    COPY_BYTES 0, CB_FRAME
    mov     %rax, %rdi
    lea     (32 + CB_PUB)(%rsp), %rsi
    mov     $65, %edx
    COPY_BYTES 0, CB_FRAME
    cmp     $QUIC_KEY_ED25519, %r13
    jne     1f
    lea     (ST_CONFIG + QUIC_CFG_KEY)(%r15), %rdi
    lea     (32 + CB_MSG)(%rsp), %rsi
    lea     (32 + CB_SIG)(%rsp), %rdx
    CALL_GLOBAL crypto_ed25519_sign
    lea     (32 + CB_DER)(%rsp), %rdi
    lea     (32 + CB_SIG)(%rsp), %rsi
    mov     $64, %edx
    COPY_BYTES 0, CB_FRAME
    mov     $64, %r12d
    jmp     2f
1:  lea     (32 + CB_MSG)(%rsp), %rdi
    lea     (32 + CB_HASH)(%rsp), %rsi
    CALL_GLOBAL crypto_sha256
    lea     (ST_CONFIG + QUIC_CFG_KEY)(%r15), %rdi
    lea     (32 + CB_HASH)(%rsp), %rsi
    lea     (32 + CB_SIG)(%rsp), %rdx
    CALL_GLOBAL crypto_secp256k1_sign
    lea     (32 + CB_SIG)(%rsp), %rdi
    lea     (32 + CB_DER)(%rsp), %rsi
    lea     (32 + CB_HASH)(%rsp), %rdx
    call    quic_der_sig_put
    mov     (32 + CB_HASH)(%rsp), %r12
2:  /* SignedKey ::= SEQUENCE { publicKey OCTET STRING, signature OCTET STRING } */
    mov     %rbx, %rdi
    mov     $0x04, %esi
    lea     ST_HOST_PROTO(%r15), %rdx
    mov     ST_HOST_PROTO_LEN(%r15), %rcx
    CERT_DER_APPEND
    mov     %rax, %rdi
    mov     $0x04, %esi
    lea     (32 + CB_DER)(%rsp), %rdx
    mov     %r12, %rcx
    CERT_DER_APPEND
    mov     %rax, %rcx
    sub     %rbx, %rcx
    mov     %rbp, %rdi
    mov     $0x30, %esi
    mov     %rbx, %rdx
    CERT_DER_APPEND                   /* B: SignedKey */
    mov     %rax, %r12
    sub     %rbp, %r12
    /* Extension ::= SEQUENCE { extnID, extnValue OCTET STRING } */
    mov     %rbx, %rdi
    mov     $0x06, %esi
    lea     414f(%rip), %rdx
    mov     $10, %ecx
    CERT_DER_APPEND
    mov     %rax, %rdi
    mov     $0x04, %esi
    mov     %rbp, %rdx
    mov     %r12, %rcx
    CERT_DER_APPEND
    mov     %rax, %rcx
    sub     %rbx, %rcx
    mov     %rbp, %rdi
    mov     $0x30, %esi
    mov     %rbx, %rdx
    CERT_DER_APPEND                   /* B: Extension */
    mov     %rax, %rcx
    sub     %rbp, %rcx
    mov     %rbx, %rdi
    mov     $0x30, %esi
    mov     %rbp, %rdx
    CERT_DER_APPEND                   /* A: Extensions */
    mov     %rax, %rcx
    sub     %rbx, %rcx
    mov     %rbp, %rdi
    mov     $0xA3, %esi
    mov     %rbx, %rdx
    CERT_DER_APPEND                   /* B: [3] Extensions */
    mov     %rax, %r12
    sub     %rbp, %r12
    /* tbsCertificate: the template, the serial, the key, then [3]. */
    mov     %rbx, %rdi
    lea     416f(%rip), %rsi
    mov     $5, %edx
    COPY_BYTES 0, CB_FRAME
    movb    $0x02, (%rax)
    movb    $8, 1(%rax)
    lea     2(%rax), %rdi
    mov     %rdi, X23(%rsp)
    mov     $8, %esi
    call    quic_random
    mov     X23(%rsp), %rax
    movzbl  (%rax), %ecx
    and     $0x3F, %ecx
    or      $0x40, %ecx                     /* a positive INTEGER with no leading zero */
    movb    %cl, (%rax)
    lea     8(%rax), %rdi
    lea     418f(%rip), %rsi
    mov     $(12 + 34 + 34 + 34), %edx
    COPY_BYTES 0, CB_FRAME
    mov     %rax, %rdi
    lea     417f(%rip), %rsi
    mov     $26, %edx
    COPY_BYTES 0, CB_FRAME
    mov     %rax, %rdi
    lea     (32 + CB_PUB)(%rsp), %rsi
    mov     $65, %edx
    COPY_BYTES 0, CB_FRAME
    mov     %rax, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    COPY_BYTES 0, CB_FRAME
    mov     %rax, %rcx
    sub     %rbx, %rcx
    mov     %rbp, %rdi
    mov     $0x30, %esi
    mov     %rbx, %rdx
    CERT_DER_APPEND                   /* B: tbsCertificate */
    mov     %rax, %r12
    sub     %rbp, %r12
    /* signatureValue: ECDSA P-256 over the SHA-256 of tbsCertificate. */
    lea     -QUIC_BL_FIXED(%rbp), %rdi      /* a ByteList header before B: in A, unused now */
    movq    $(512 + QUIC_BL_FIXED), QUIC_BL_SIZE(%rdi)
    movq    $QUIC_BL_FIXED, QUIC_BL_OFFSET(%rdi)
    mov     %r12, QUIC_BL_COUNT(%rdi)
    lea     (32 + CB_HASH)(%rsp), %rsi
    CALL_GLOBAL crypto_sha256
    lea     ST_CERT_PRIV(%r15), %rdi
    lea     (32 + CB_HASH)(%rsp), %rsi
    lea     (32 + CB_SIG)(%rsp), %rdx
    CALL_GLOBAL crypto_p256_sign
    movb    $0, (32 + CB_DER + 7)(%rsp)
    lea     (32 + CB_SIG)(%rsp), %rdi
    lea     (32 + CB_DER + 8)(%rsp), %rsi
    lea     (32 + CB_HASH)(%rsp), %rdx
    call    quic_der_sig_put
    mov     (32 + CB_HASH)(%rsp), %rax
    lea     1(%rax), %r13                   /* the BIT STRING content */
    /* Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue } */
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    COPY_BYTES 0, CB_FRAME
    mov     %rax, %rdi
    lea     418f(%rip), %rsi
    mov     $12, %edx
    COPY_BYTES 0, CB_FRAME
    mov     %rax, %rdi
    mov     $0x03, %esi
    lea     (32 + CB_DER + 7)(%rsp), %rdx
    mov     %r13, %rcx
    CERT_DER_APPEND
    mov     %rax, %rcx
    sub     %rbx, %rcx
    lea     ST_CERT(%r15), %rdi
    mov     $0x30, %esi
    mov     %rbx, %rdx
    CERT_DER_APPEND
    lea     ST_CERT(%r15), %rcx
    sub     %rcx, %rax
    mov     %rax, ST_CERT_LEN(%r15)
    LEAVE   COPY_LOCALS, CB_FRAME
END_FUNCTION quic_cert_build

/* ---------------------------------------------------------------- Constants of the certificate */

    .p2align 3
/* Ed25519: 1.3.101.112 */
411:
    .byte   0x2B, 0x65, 0x70
/* id-ecPublicKey: 1.2.840.10045.2.1 */
412:
    .byte   0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01
/* prime256v1: 1.2.840.10045.3.1.7 */
413:
    .byte   0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07
/* The libp2p Public Key Extension: 1.3.6.1.4.1.53594.1.1 */
414:
    .byte   0x2B, 0x06, 0x01, 0x04, 0x01, 0x83, 0xA2, 0x5A, 0x01, 0x01
415:
    .ascii  "libp2p-tls-handshake:"
/* tbsCertificate up to the serial: version [0] INTEGER 2. */
416:
    .byte   0xA0, 0x03, 0x02, 0x01, 0x02
/* SubjectPublicKeyInfo of a P-256 key, up to the point. */
417:
    .byte   0x30, 0x59, 0x30, 0x13, 0x06, 0x07, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01
    .byte   0x06, 0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07, 0x03, 0x42, 0x00
/* signature ecdsa-with-SHA256, issuer, validity (1975 to 4096), subject: as the test vectors of tls.md. */
418:
    .byte   0x30, 0x0A, 0x06, 0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x04, 0x03, 0x02
    .byte   0x30, 0x20, 0x31, 0x12, 0x30, 0x10, 0x06, 0x03, 0x55, 0x04, 0x0A, 0x13, 0x09
    .ascii  "libp2p.io"
    .byte   0x31, 0x0A, 0x30, 0x08, 0x06, 0x03, 0x55, 0x04, 0x05, 0x13, 0x01, 0x31
    .byte   0x30, 0x20, 0x17, 0x0D
    .ascii  "750101130000Z"
    .byte   0x18, 0x0F
    .ascii  "40960101130000Z"
    .byte   0x30, 0x20, 0x31, 0x12, 0x30, 0x10, 0x06, 0x03, 0x55, 0x04, 0x0A, 0x13, 0x09
    .ascii  "libp2p.io"
    .byte   0x31, 0x0A, 0x30, 0x08, 0x06, 0x03, 0x55, 0x04, 0x05, 0x13, 0x01, 0x31
    .p2align 2

/*
 * The certificate of the libp2p TLS handshake (libp2p/specs tls/tls.md):
 * DER reading, the checks of a peer certificate, and the host key signature
 * of the libp2p Public Key Extension.
 */

/* ---------------------------------------------------------------- DER */

/* quic_der_next(base, extent, tlv) reads a canonical DER header.
 * extent holds the byte count and byte offset from the aligned base. tlv
 * holds the tag and offsets relative to the DER cursor on success.
 */
LOCAL_FUNCTION quic_der_next
    UNWIND_END_PROLOGUE
    ldr     x9, [x1, #8]
    add     x0, x0, x9
    ldr     x3, [x1]
    cmp     x3, #2
    b.lo    8f
    ldrb    w4, [x0]
    cbz     w4, 8f
    and     w5, w4, #0x1f
    cmp     w5, #0x1f
    b.eq    8f
    ldrb    w5, [x0, #1]
    mov     x6, #2
    cmp     w5, #0x80
    b.lo    1f
    cmp     w5, #0x81
    b.eq    2f
    cmp     w5, #0x82
    b.ne    8f
    cmp     x3, #4
    b.lo    8f
    ldrb    w5, [x0, #2]
    cbz     w5, 8f
    ldrb    w7, [x0, #3]
    orr     w5, w7, w5, lsl #8
    mov     x6, #4
    b       1f
2:  cmp     x3, #3
    b.lo    8f
    ldrb    w5, [x0, #2]
    cmp     w5, #0x80
    b.lo    8f
    mov     x6, #3
1:  add     x7, x6, x5
    cmp     x7, x3
    b.hi    8f
    str     x4, [x2, #QUIC_DER_TLV_TAG]
    str     x6, [x2, #QUIC_DER_TLV_START]
    str     x7, [x2, #QUIC_DER_TLV_STOP]
    mov     x0, #QUIC_OK
    ret
8:  mov     x0, #QUIC_INVALID_ARGUMENT
    ret
END_FUNCTION quic_der_next

/* The cursor and end lie in the enclosing certificate buffer. Its
 * aligned backing range also covers the bytes before the certificate cursor
 * in TLS. Borrow the aligned window through end and store its DER offset.
 */
.macro DER_NEXT_LEGACY slot
    subs    x3, x1, x0
    b.lo    90f
    and     x4, x0, #7
    stp     x3, x4, [sp, #\slot]
    stp     x0, x2, [sp, #(\slot + 16)]
    sub     x0, x0, x4
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 32)
    bl      quic_der_next
    cbnz    x0, 90f
    ldp     x3, x2, [sp, #(\slot + 16)]
    ldr     x4, [sp, #(\slot + 32 + QUIC_DER_TLV_TAG)]
    ldr     x5, [sp, #(\slot + 32 + QUIC_DER_TLV_START)]
    ldr     x6, [sp, #(\slot + 32 + QUIC_DER_TLV_STOP)]
    add     x5, x3, x5
    add     x6, x3, x6
    stp     x4, x5, [x2]
    str     x6, [x2, #16]
    mov     x0, #1
    b       91f
90: mov     x0, #0
91:
.endm

/* quic_der_take(base, tag, extent, tlv) reads a canonical DER header of tag.
 * extent holds the byte count and byte offset from the aligned base.
 * The output uses offsets relative to the DER cursor.
 */
LOCAL_FUNCTION quic_der_take
    UNWIND_END_PROLOGUE
    ldr     x9, [x2, #8]
    add     x0, x0, x9
    mov     x9, x3
    ldr     x3, [x2]
    mov     x2, x9
    cmp     x3, #2
    b.lo    8f
    ldrb    w4, [x0]
    cbz     w4, 8f
    and     w5, w4, #0x1f
    cmp     w5, #0x1f
    b.eq    8f
    ldr     x8, [x1]
    cmp     x4, x8
    b.ne    8f
    ldrb    w5, [x0, #1]
    mov     x6, #2
    cmp     w5, #0x80
    b.lo    1f
    cmp     w5, #0x81
    b.eq    2f
    cmp     w5, #0x82
    b.ne    8f
    cmp     x3, #4
    b.lo    8f
    ldrb    w5, [x0, #2]
    cbz     w5, 8f
    ldrb    w7, [x0, #3]
    orr     w5, w7, w5, lsl #8
    mov     x6, #4
    b       1f
2:  cmp     x3, #3
    b.lo    8f
    ldrb    w5, [x0, #2]
    cmp     w5, #0x80
    b.lo    8f
    mov     x6, #3
1:  add     x7, x6, x5
    cmp     x7, x3
    b.hi    8f
    str     x4, [x2, #QUIC_DER_TLV_TAG]
    str     x6, [x2, #QUIC_DER_TLV_START]
    str     x7, [x2, #QUIC_DER_TLV_STOP]
    mov     x0, #QUIC_OK
    ret
8:  mov     x0, #QUIC_INVALID_ARGUMENT
    ret
END_FUNCTION quic_der_take

/* Borrow the aligned window through end as with DER_NEXT_LEGACY.
 * The 64-byte caller slot holds extent, cursor, output pointer, tag and TLV.
 */
.macro DER_TAKE_LEGACY slot
    subs    x4, x1, x0
    b.lo    90f
    and     x5, x0, #7
    stp     x4, x5, [sp, #\slot]
    stp     x0, x2, [sp, #(\slot + 16)]
    str     x3, [sp, #(\slot + 32)]
    sub     x0, x0, x5
    add     x1, sp, #(\slot + 32)
    add     x2, sp, #\slot
    add     x3, sp, #(\slot + 40)
    bl      quic_der_take
    cbnz    x0, 90f
    ldp     x3, x2, [sp, #(\slot + 16)]
    ldp     x4, x5, [sp, #(\slot + 40)]
    ldr     x0, [sp, #(\slot + 56)]
    add     x5, x3, x5
    add     x0, x3, x0
    stp     x4, x5, [x2]
    str     x0, [x2, #16]
    b       91f
90:  mov     x0, #0
91:
.endm

/* quic_bytes_is(p, n, q, m, equal) -> status.
 * The length and result words are aligned. Equal lengths use quic_equal's
 * full-span comparison with the original return address. */
LOCAL_FUNCTION quic_bytes_is
    UNWIND_END_PROLOGUE
    ldr     x5, [x1]
    ldr     x6, [x3]
    cmp     x5, x6
    b.ne    1f
    mov     x5, x1
    mov     x1, x2
    mov     x2, x5
    mov     x3, x4
    b       quic_equal
1:  str     xzr, [x4]
    mov     x0, #0
    ret
END_FUNCTION quic_bytes_is

/* Pass the two length words and the result word in private caller storage. */
.macro BYTES_IS slot
    stp     x1, x3, [sp, #\slot]
    add     x1, sp, #\slot
    add     x3, sp, #(\slot + 8)
    add     x4, sp, #(\slot + 16)
    bl      quic_bytes_is
    ldr     x0, [sp, #(\slot + 16)]
.endm

/* quic_der_digits(p, n, number) -> status.
 * n points to the accessible byte count. number receives the decimal word
 * or the all-ones word for malformed input. Status is always zero.
 */
LOCAL_FUNCTION quic_der_digits
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    mov     x3, #0
1:  cbz     x1, 2f
    ldrb    w4, [x0], #1
    sub     x4, x4, #48
    cmp     x4, #9
    b.hi    8f
    add     x3, x3, x3, lsl #2
    add     x3, x4, x3, lsl #1
    sub     x1, x1, #1
    b       1b
8:  mov     x3, #-1
2:  str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION quic_der_digits

/* Stage exactly one wire field and pass three separate aligned buffers. */
.macro DER_TIME_DIGITS count
    ldrb    w9, [x0]
    strb    w9, [sp, #112]
    ldrb    w9, [x0, #1]
    strb    w9, [sp, #113]
    .if \count == 4
    ldrb    w9, [x0, #2]
    strb    w9, [sp, #114]
    ldrb    w9, [x0, #3]
    strb    w9, [sp, #115]
    .endif
    add     x0, sp, #112
    mov     x1, #\count
    str     x1, [sp, #96]
    add     x1, sp, #96
    add     x2, sp, #104
    bl      quic_der_digits
    ldr     x0, [sp, #104]
.endm

/*
 * quic_der_time(tag, p, n) -> the Unix time in seconds of a UTCTime
 * YYMMDDHHMMSSZ (years 1950 to 2049) or a GeneralizedTime YYYYMMDDHHMMSSZ
 * (RFC 5280 section 4.1.2.5), as a signed number; or the NONE value
 * (all ones) when the time is malformed.
 * x19 p, x20 the year, x21 month, x22 day, x23 seconds of the day.
 */
LOCAL_FUNCTION quic_der_time
    ENTER   32
    mov     x19, x1
    cmp     x0, #0x17
    b.eq    1f
    cmp     x0, #0x18
    b.ne    8f
    cmp     x2, #15
    b.ne    8f
    ldrb    w9, [x19, #14]
    cmp     w9, #'Z'
    b.ne    8f
    mov     x0, x19
    DER_TIME_DIGITS 4
    cmn     x0, #1
    b.eq    8f
    mov     x20, x0
    add     x19, x19, #4
    b       2f
1:  cmp     x2, #13
    b.ne    8f
    ldrb    w9, [x19, #12]
    cmp     w9, #'Z'
    b.ne    8f
    mov     x0, x19
    DER_TIME_DIGITS 2
    cmn     x0, #1
    b.eq    8f
    add     x20, x0, #1900
    cmp     x0, #50
    b.hs    3f
    add     x20, x0, #2000
3:  add     x19, x19, #2
2:  mov     x0, x19                         /* MM */
    DER_TIME_DIGITS 2
    sub     x21, x0, #1
    cmp     x21, #11
    b.hi    8f
    add     x21, x21, #1
    add     x0, x19, #2                     /* DD */
    DER_TIME_DIGITS 2
    sub     x22, x0, #1
    cmp     x22, #30
    b.hi    8f
    add     x22, x22, #1
    add     x0, x19, #4                     /* HH */
    DER_TIME_DIGITS 2
    cmp     x0, #23
    b.hi    8f
    mov     x9, #3600
    mul     x23, x0, x9
    add     x0, x19, #6                     /* MM */
    DER_TIME_DIGITS 2
    cmp     x0, #59
    b.hi    8f
    mov     x9, #60
    madd    x23, x0, x9, x23
    add     x0, x19, #8                     /* SS */
    DER_TIME_DIGITS 2
    cmp     x0, #60
    b.hi    8f
    add     x23, x23, x0
    /* Days from 1970-01-01 (H. Hinnant's days_from_civil), for years 0 and later. */
    cmp     x21, #2
    cset    x9, ls
    sub     x20, x20, x9                    /* y */
    mov     x9, #400
    udiv    x10, x20, x9                    /* era */
    msub    x11, x10, x9, x20               /* yoe */
    add     x12, x21, #9
    mov     x13, #12
    udiv    x14, x12, x13
    msub    x12, x14, x13, x12              /* mp = (m + 9) mod 12 */
    mov     x13, #153
    mul     x12, x12, x13
    add     x12, x12, #2
    mov     x13, #5
    udiv    x12, x12, x13
    add     x12, x12, x22
    sub     x12, x12, #1                    /* doy */
    mov     x13, #365
    mul     x14, x11, x13
    add     x14, x14, x11, lsr #2
    mov     x13, #100
    udiv    x15, x11, x13
    sub     x14, x14, x15
    add     x14, x14, x12                   /* doe */
    MOV64   x13, 146097
    mul     x15, x10, x13
    add     x15, x15, x14
    MOV64   x13, 719468
    sub     x15, x15, x13                   /* days, signed */
    MOV64   x13, 86400
    madd    x0, x15, x13, x23
    b       9f
8:  mov     x0, #-1
9:  LEAVE   32
END_FUNCTION quic_der_time

/* ---------------------------------------------------------------- ECDSA signatures in DER */

/*
 * quic_der_int_get(input, bounds, next, magnitude) -> status.
 * Bounds words are input count, start offset, next capacity and magnitude capacity.
 * A zero next offset reports invalid DER. Validate all fields before publication.
 */
LOCAL_FUNCTION quic_der_int_get
    UNWIND_END_PROLOGUE
    ldr     x9, [x1, #16]
    cmp     x9, #8
    b.lo    9f
    ldr     x9, [x1, #24]
    cmp     x9, #32
    b.lo    9f
    ldr     x8, [x1, #8]
    ldr     x9, [x1]
    cmp     x8, x9
    b.hi    8f
    sub     x9, x9, x8
    cmp     x9, #3
    b.lo    8f
    add     x0, x0, x8
    ldrb    w10, [x0]
    cmp     x10, #2
    b.ne    8f
    ldrb    w10, [x0, #1]
    cbz     x10, 8f
    cmp     x10, #33
    b.hi    8f
    sub     x9, x9, #2
    cmp     x10, x9
    b.hi    8f
    add     x0, x0, #2
    ldrb    w11, [x0]
    cmp     x11, #128
    b.hs    8f
    cbnz    x11, 1f
    cmp     x10, #1
    b.eq    8f
    ldrb    w11, [x0, #1]
    cmp     x11, #128
    b.lo    8f
    b       2f
1:  cmp     x10, #32
    b.hi    8f
2:  add     x8, x8, x10
    add     x8, x8, #2
    str     x8, [x2]
    cmp     x10, #33
    b.ne    3f
    add     x0, x0, #1
    sub     x10, x10, #1
3:  mov     x9, #32
    sub     x9, x9, x10
    cbz     x9, 5f
4:  strb    wzr, [x3]
    add     x3, x3, #1
    sub     x9, x9, #1
    cbnz    x9, 4b
5:  ldrb    w11, [x0]
    strb    w11, [x3]
    add     x0, x0, #1
    add     x3, x3, #1
    sub     x10, x10, #1
    cbnz    x10, 5b
    mov     x0, #0
    ret
8:  str     xzr, [x2]
    mov     x0, #0
    ret
9:  mov     x0, #1
    ret
END_FUNCTION quic_der_int_get

/* input, bounds (count, found capacity, signature capacity), found, signature */
LOCAL_FUNCTION quic_der_sig_get
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x9, [x1, #8]
    cmp     x9, #8
    b.lo    7f
    ldr     x9, [x1, #16]
    cmp     x9, #64
    b.lo    7f
    stp     x0, x2, [sp, #56]
    str     x3, [sp, #72]
    ldr     x9, [x1]
    cmp     x9, #8
    b.lo    8f
    cmp     x9, #72
    b.hi    8f
    ldrb    w10, [x0]
    cmp     w10, #0x30
    b.ne    8f
    ldrb    w10, [x0, #1]
    sub     x11, x9, #2
    cmp     x10, x11
    b.ne    8f
    mov     x10, #2
    stp     x9, x10, [sp, #16]
    mov     x9, #8
    mov     x10, #32
    stp     x9, x10, [sp, #32]
    add     x1, sp, #16
    add     x2, sp, #48
    bl      quic_der_int_get
    ldr     x9, [sp, #48]
    cbz     x9, 8f
    str     x9, [sp, #24]
    ldr     x0, [sp, #56]
    add     x1, sp, #16
    add     x2, sp, #48
    ldr     x3, [sp, #72]
    add     x3, x3, #32
    bl      quic_der_int_get
    ldr     x9, [sp, #48]
    ldr     x10, [sp, #16]
    cmp     x9, x10
    b.ne    8f
    mov     x9, #1
    b       9f
7:  mov     x0, #1
    b       6f
8:  mov     x9, #0
9:  ldr     x2, [sp, #64]
    str     x9, [x2]
    mov     x0, #0
6:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_der_sig_get

/* Stage a possibly unaligned wire slice for the aligned DER reader. */
.set DER_SIG_WIRE_LOCALS, 96
.macro DER_SIG_GET_WIRE reject, offset
    cmp     x1, #8
    b.lo    \reject
    cmp     x1, #72
    b.hi    \reject
    mov     x9, #8
    mov     x10, #64
    stp     x1, x9, [sp, #\offset]
    str     x10, [sp, #(\offset + 16)]
    add     x9, sp, #(\offset + 24)
    mov     x10, #0
1:  ldrb    w11, [x0, x10]
    strb    w11, [x9, x10]
    add     x10, x10, #1
    cmp     x10, x1
    b.lo    1b
    mov     x0, x9
    add     x1, sp, #\offset
    bl      quic_der_sig_get
.endm

/* quic_der_int_put(src, dst, written) -> status. The three extents are 32, 35 and 8 bytes. */
LOCAL_FUNCTION quic_der_int_put
    UNWIND_END_PROLOGUE
    mov     x3, #32
1:  ldrb    w4, [x0]
    cmp     x3, #1
    b.eq    2f
    cbnz    w4, 2f
    add     x0, x0, #1
    sub     x3, x3, #1
    b       1b
2:  mov     w5, #2
    strb    w5, [x1]
    mov     x5, x3
    cmp     w4, #128
    b.lo    3f
    strb    wzr, [x1, #2]
    add     x5, x5, #1
    strb    w5, [x1, #1]
    add     x1, x1, #3
    b       4f
3:  strb    w5, [x1, #1]
    add     x1, x1, #2
4:  add     x5, x5, #2
    str     x5, [x2]
5:  ldrb    w4, [x0]
    strb    w4, [x1]
    add     x0, x0, #1
    add     x1, x1, #1
    sub     x3, x3, #1
    cbnz    x3, 5b
    mov     x0, #0
    ret
END_FUNCTION quic_der_int_put

/* quic_der_sig_put(src, dst, written) -> status. The extents are 64, 72 and 8 bytes. */
LOCAL_FUNCTION quic_der_sig_put
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    add     x1, x1, #2
    add     x2, sp, #40
    bl      quic_der_int_put
    ldr     x0, [sp, #16]
    add     x0, x0, #32
    ldr     x1, [sp, #24]
    ldr     x3, [sp, #40]
    add     x1, x1, #2
    add     x1, x1, x3
    add     x2, sp, #48
    bl      quic_der_int_put
    ldr     x0, [sp, #40]
    ldr     x3, [sp, #48]
    add     x0, x0, x3
    ldr     x1, [sp, #24]
    mov     w3, #0x30
    strb    w3, [x1, #0]
    strb    w0, [x1, #1]
    add     x0, x0, #2
    ldr     x2, [sp, #32]
    str     x0, [x2]
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_der_sig_put

/*
 * quic_low_s(s): normalize the 32-byte big-endian signature scalar in
 * place, returning QUIC_INVALID_ARGUMENT for zero or s >= n.
 */
LOCAL_FUNCTION quic_low_s
    UNWIND_END_PROLOGUE
    ldp     x2, x3, [x0]
    ldp     x4, x5, [x0, #16]
    rev     x2, x2
    rev     x3, x3
    rev     x4, x4
    rev     x5, x5
    orr     x6, x2, x3
    orr     x6, x6, x4
    orr     x6, x6, x5
    cbz     x6, 8f
    /* n / 2 = 7FFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF 5D576E73 57A4501D DFE92F46 681B20A0 */
    MOV64   x6, 0x7FFFFFFFFFFFFFFF
    mov     x7, #-1
    MOV64   x8, 0x5D576E7357A4501D
    MOV64   x9, 0xDFE92F46681B20A0
    cmp     x2, x6
    b.hi    1f
    b.lo    9f
    cmp     x3, x7
    b.hi    1f
    b.lo    9f
    cmp     x4, x8
    b.hi    1f
    b.lo    9f
    cmp     x5, x9
    b.ls    9f
1:  /* s = n - s, with n = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFE BAAEDCE6 AF48A03B BFD25E8C D0364141 */
    MOV64   x9, 0xBFD25E8CD0364141
    MOV64   x8, 0xBAAEDCE6AF48A03B
    mov     x7, #-2
    mov     x6, #-1
    subs    x5, x9, x5
    sbcs    x4, x8, x4
    sbcs    x3, x7, x3
    sbcs    x2, x6, x2
    b.lo    8f
    orr     x6, x2, x3
    orr     x6, x6, x4
    orr     x6, x6, x5
    cbz     x6, 8f
    rev     x2, x2
    rev     x3, x3
    rev     x4, x4
    rev     x5, x5
    stp     x2, x3, [x0]
    stp     x4, x5, [x0, #16]
9:  mov     x0, #QUIC_OK
    ret
8:  mov     x0, #QUIC_INVALID_ARGUMENT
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
.set X_SAVE_KIND, 208                   /* X_KIND and X_KEYP while an ECDSA host key is read */
.set X_SAVE_KEYP, 216
.set X_SIZE, 224

/*
 * quic_cert_alg(content, n, kind) writes the signature-algorithm kind, or
 * zero on rejection, and returns status zero. n points to the accessible
 * extent of the aligned AlgorithmIdentifier contents.
 */
LOCAL_FUNCTION quic_cert_alg
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    mov     x4, #0
    cmp     x3, #10
    b.ne    7f
    ldr     x5, [x0]
    movz    x6, #0x0806
    movk    x6, #0x862a, lsl #16
    movk    x6, #0xce48, lsl #32
    movk    x6, #0x043d, lsl #48
    cmp     x5, x6
    b.ne    9f
    ldrh    w5, [x0, #8]
    cmp     x5, #0x0203
    b.ne    9f
    mov     x4, #QUIC_CERT_P256
    b       9f
7:  cmp     x3, #5
    b.ne    9f
    ldr     w5, [x0]
    movz    x6, #0x0306
    movk    x6, #0x652b, lsl #16
    cmp     x5, x6
    b.ne    9f
    ldrb    w5, [x0, #4]
    cmp     x5, #0x70
    b.ne    9f
    mov     x4, #QUIC_CERT_ED25519
9:  str     x4, [x2]
    mov     x0, #0
    ret
END_FUNCTION quic_cert_alg

/*
 * quic_cert_spki(p, end) -> 1 when the SubjectPublicKeyInfo content at p is a
 * P-256 key (id-ecPublicKey, prime256v1, 65 bytes from 0x04) or an Ed25519
 * key (32 bytes); X_KIND and X_KEYP get its kind and bytes. Else 0.
 * x24 the context; x19 the end, x20 the end of the AlgorithmIdentifier.
 */
LOCAL_FUNCTION quic_cert_spki
    ENTER   (32 + 64)
    mov     x19, x1
    add     x2, x24, #X_TLV
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + 32)
    cbz     x0, 8f
    mov     x21, x0                         /* after the AlgorithmIdentifier */
    ldr     x22, [x24, #X_TLV + 8]
    ldr     x20, [x24, #X_TLV + 16]
    mov     x0, x22
    mov     x1, x20
    add     x2, x24, #X_TLV
    mov     x3, #0x06
    DER_TAKE_LEGACY (96 + 32)
    cbz     x0, 8f
    mov     x22, x0                         /* after the OID */
    ldr     x0, [x24, #X_TLV + 8]
    ldr     x1, [x24, #X_TLV + 16]
    sub     x1, x1, x0
    adr     x2, 412f
    mov     x3, #7
    BYTES_IS (96)
    cbnz    x0, 1f
    ldr     x0, [x24, #X_TLV + 8]
    ldr     x1, [x24, #X_TLV + 16]
    sub     x1, x1, x0
    adr     x2, 411f
    mov     x3, #3
    BYTES_IS (96)
    cbz     x0, 8f
    cmp     x22, x20                        /* Ed25519: no parameters */
    b.ne    8f
    mov     x23, #QUIC_CERT_ED25519
    mov     x25, #33
    b       2f
1:  mov     x0, x22                         /* id-ecPublicKey: the curve */
    mov     x1, x20
    add     x2, x24, #X_TLV
    mov     x3, #0x06
    DER_TAKE_LEGACY (96 + 32)
    cmp     x0, x20
    b.ne    8f
    ldr     x0, [x24, #X_TLV + 8]
    sub     x1, x20, x0
    adr     x2, 413f
    mov     x3, #8
    BYTES_IS (96)
    cbz     x0, 8f
    mov     x23, #QUIC_CERT_P256
    mov     x25, #66
2:  mov     x0, x21                         /* the BIT STRING */
    mov     x1, x19
    add     x2, x24, #X_TLV
    mov     x3, #0x03
    DER_TAKE_LEGACY (96 + 32)
    cmp     x0, x19
    b.ne    8f
    ldr     x9, [x24, #X_TLV + 8]
    ldr     x10, [x24, #X_TLV + 16]
    sub     x10, x10, x9
    cmp     x10, x25
    b.ne    8f
    ldrb    w11, [x9]
    cbnz    w11, 8f                         /* no unused bits */
    add     x9, x9, #1
    cmp     x23, #QUIC_CERT_P256
    b.ne    3f
    ldrb    w11, [x9]
    cmp     w11, #4
    b.ne    8f
3:  str     x23, [x24, #X_KIND]
    str     x9, [x24, #X_KEYP]
    mov     x0, #1
    b       9f
8:  mov     x0, #0
9:  LEAVE   (32 + 64)
END_FUNCTION quic_cert_spki

/*
 * quic_cert_exts(p, end) -> 1 when the Extensions content at p is a SEQUENCE
 * of Extension elements with one libp2p extension (X_EXT, X_EXT_END) and no
 * other critical extension outside the six-OID policy; else 0. x24 the context.
 * x19 the end of the list, x20 the position, x21 the end of one Extension,
 * x22 critical.
 */
LOCAL_FUNCTION quic_cert_exts
    ENTER   (32 + 80)
    mov     x9, x1
    add     x2, x24, #X_TLV
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + 32)
    cbz     x0, 8f
    ldr     x20, [x24, #X_TLV + 8]
    ldr     x19, [x24, #X_TLV + 16]
1:  cmp     x20, x19
    b.hs    5f
    mov     x0, x20
    mov     x1, x19
    add     x2, x24, #X_TLV
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + 32)
    cbz     x0, 8f
    mov     x21, x0
    ldr     x0, [x24, #X_TLV + 8]
    mov     x1, x21
    add     x2, x24, #X_TLV2
    mov     x3, #0x06
    DER_TAKE_LEGACY (96 + 32)
    cbz     x0, 8f
    mov     x20, x0                         /* after the OID */
    mov     x22, #0
    mov     x0, x20
    mov     x1, x21
    add     x2, x24, #X_TLV
    DER_NEXT_LEGACY (96 + 32)
    cbz     x0, 8f
    ldr     x9, [x24, #X_TLV]
    cmp     x9, #0x01                       /* critical BOOLEAN */
    b.ne    2f
    ldr     x10, [x24, #X_TLV + 8]
    ldr     x11, [x24, #X_TLV + 16]
    sub     x12, x11, x10
    cmp     x12, #1
    b.ne    8f
    ldrb    w22, [x10]
    mov     x20, x11
    mov     x0, x20
    mov     x1, x21
    add     x2, x24, #X_TLV
    DER_NEXT_LEGACY (96 + 32)
    cbz     x0, 8f
    ldr     x9, [x24, #X_TLV]
2:  cmp     x9, #0x04                       /* extnValue */
    b.ne    8f
    ldr     x9, [x24, #X_TLV + 16]
    cmp     x9, x21
    b.ne    8f
    ldr     x0, [x24, #X_TLV2 + 8]
    ldr     x1, [x24, #X_TLV2 + 16]
    sub     x1, x1, x0
    adr     x2, 414f
    mov     x3, #10
    BYTES_IS (96)
    cbz     x0, 3f
    ldr     x9, [x24, #X_EXT]
    cbnz    x9, 8f                          /* two libp2p extensions */
    ldr     x9, [x24, #X_TLV + 8]
    ldr     x10, [x24, #X_TLV + 16]
    str     x9, [x24, #X_EXT]
    str     x10, [x24, #X_EXT_END]
    b       4f
3:  cbz     x22, 4f                         /* a critical extension: check the six-OID policy */
    ldr     x0, [x24, #X_TLV2 + 8]
    ldr     x1, [x24, #X_TLV2 + 16]
    subs    x1, x1, x0
    b.lo    8f
    cmp     x1, #3
    b.ne    8f
    /* The parsed OID spans three bytes. Stage it at an aligned base. */
    ldrb    w9, [x0]
    ldrb    w10, [x0, #1]
    ldrb    w11, [x0, #2]
    strb    w9, [sp, #112]
    strb    w10, [sp, #113]
    strb    w11, [sp, #114]
    str     x1, [sp, #96]
    add     x0, sp, #112
    add     x1, sp, #96
    add     x2, sp, #104
    bl      quic_ext_understood
    ldr     x9, [sp, #104]
    cbz     x9, 8f
4:  mov     x20, x21
    b       1b
5:  mov     x0, #1
    b       9f
8:  mov     x0, #0
9:  LEAVE   (32 + 80)
END_FUNCTION quic_cert_exts

/*
 * quic_ext_understood(oid, n, understood) writes a u64 flag for the six
 * critical extension OIDs in the local policy (2.5.29.14, 15, 17, 19, 35,
 * 37) and returns status 0. All three buffers start at 8-byte aligned
 * addresses. n points to the independently accessible u64 OID extent.
 */
LOCAL_FUNCTION quic_ext_understood
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    cmp     x1, #3
    b.ne    8f
    ldrb    w5, [x0]
    cmp     w5, #0x55
    b.ne    8f
    ldrb    w5, [x0, #1]
    cmp     w5, #0x1D
    b.ne    8f
    ldrb    w5, [x0, #2]
    cmp     w5, #0x25
    b.hi    8f
    mov     x3, #1
    lsl     x3, x3, x5
    MOV64   x4, ((1 << 0x0E) | (1 << 0x0F) | (1 << 0x11) | (1 << 0x13) | (1 << 0x23) | (1 << 0x25))
    tst     x3, x4
    cset    x0, ne
    b       9f
8:  mov     x0, #0
9:  str     x0, [x2]
    mov     x0, #0
    ret
END_FUNCTION quic_ext_understood

/* quic_pb_key(p, n, out): canonical Type then Data, with one-byte varints.
 * The caller supplies the readable span extent in *n.
 * Output stores a type, an offset from p, and a Data length. Leaf.
 */
LOCAL_FUNCTION quic_pb_key
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    cmp     x1, #4
    b.lo    8f
    ldrb    w3, [x0]
    cmp     w3, #0x08
    b.ne    8f
    ldrb    w4, [x0, #1]
    cmp     w4, #128
    b.hs    8f
    ldrb    w3, [x0, #2]
    cmp     w3, #0x12
    b.ne    8f
    ldrb    w5, [x0, #3]
    cmp     w5, #128
    b.hs    8f
    sub     x1, x1, #4
    cmp     x1, x5
    b.ne    8f
    str     x4, [x2, #QUIC_PB_KEY_TYPE]
    mov     x3, #4
    str     x3, [x2, #QUIC_PB_KEY_DATA_OFFSET]
    str     x5, [x2, #QUIC_PB_KEY_DATA_LEN]
    mov     x0, #0
    ret
8:  mov     x0, #QUIC_INVALID_ARGUMENT
    ret
END_FUNCTION quic_pb_key

/*
 * quic_cert_selfsig() -> 1 when the signature of the certificate verifies
 * with its own key: ECDSA P-256 over the SHA-256 of tbsCertificate, or
 * Ed25519 over tbsCertificate. x23 the work area, x24 the context.
 */
LOCAL_FUNCTION quic_cert_selfsig
    ENTER   (COPY_LOCALS + DER_SIG_WIRE_LOCALS)
    ldr     x1, [x24, #X_TBS]
    ldr     x2, [x24, #X_TBS_END]
    sub     x19, x2, x1
    MOV64   x9, (QUIC_BL_FIXED + QUIC_CERT_MAX)
    BYTELIST x23, CW_TBS, (QUIC_BL_FIXED + QUIC_CERT_MAX), x19
    add     x0, x23, #(CW_TBS + QUIC_BL_FIXED)
    mov     x2, x19
    COPY_BYTES 0
    ldr     x9, [x24, #X_KIND]
    cmp     x9, #QUIC_CERT_ED25519
    b.ne    1f
    ldr     x9, [x24, #X_SIG_LEN]
    cmp     x9, #64
    b.ne    8f
    add     x0, x23, #CW_SIG
    ldr     x1, [x24, #X_SIG]
    mov     x2, #64
    COPY_BYTES 0
    add     x0, x23, #CW_KEY
    ldr     x1, [x24, #X_KEYP]
    mov     x2, #32
    COPY_BYTES 0
    add     x0, x23, #CW_KEY
    add     x1, x23, #CW_TBS
    add     x2, x23, #CW_SIG
    add     x3, x23, #CW_VALID
    CALL_GLOBAL crypto_ed25519_verify
    b       2f
1:  ldr     x0, [x24, #X_SIG]
    ldr     x1, [x24, #X_SIG_LEN]
    add     x2, x23, #CW_VALID
    add     x3, x23, #CW_SIG
    DER_SIG_GET_WIRE 8f, (96 + COPY_LOCALS)
    cbnz    x0, 8f
    ldr     x9, [x23, #CW_VALID]
    cbz     x9, 8f
    add     x0, x23, #CW_TBS
    add     x1, x23, #CW_HASH
    CALL_GLOBAL crypto_sha256
    add     x0, x23, #CW_KEY
    ldr     x1, [x24, #X_KEYP]
    mov     x2, #65
    COPY_BYTES 0
    add     x0, x23, #CW_KEY
    add     x1, x23, #CW_HASH
    add     x2, x23, #CW_SIG
    add     x3, x23, #CW_VALID
    CALL_GLOBAL crypto_p256_verify
2:  cbnz    x0, 8f
    ldr     x0, [x23, #CW_VALID]
    b       9f
8:  mov     x0, #0
9:  LEAVE   (COPY_LOCALS + DER_SIG_WIRE_LOCALS)
END_FUNCTION quic_cert_selfsig

/*
 * quic_host_verify() -> 1 when the SignedKey of the libp2p extension holds a
 * PublicKey of type Ed25519, Secp256k1 or ECDSA (P-256), and its signature of
 * "libp2p-tls-handshake:" || the SubjectPublicKeyInfo of the certificate
 * verifies with that key: Ed25519 over the message; ECDSA over its SHA-256,
 * in DER, a secp256k1 s above n / 2 taken as n - s. x23 the work area,
 * x24 the context. x19 the SignedKey end, x20 the message length.
 */
LOCAL_FUNCTION quic_host_verify
    ENTER   ((COPY_LOCALS + 64) + DER_SIG_WIRE_LOCALS)
    ldr     x0, [x24, #X_EXT]
    ldr     x1, [x24, #X_EXT_END]
    add     x2, x24, #X_TLV
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    ldr     x9, [x24, #X_EXT_END]
    cmp     x0, x9
    b.ne    8f
    ldr     x0, [x24, #X_TLV + 8]
    ldr     x19, [x24, #X_TLV + 16]
    mov     x1, x19
    add     x2, x24, #X_TLV2
    mov     x3, #0x04
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    mov     x20, x0
    ldr     x9, [x24, #X_TLV2 + 8]
    ldr     x10, [x24, #X_TLV2 + 16]
    sub     x10, x10, x9
    str     x9, [x24, #X_PROTO]
    str     x10, [x24, #X_PROTO_LEN]
    cmp     x10, #QUIC_HOST_MAX
    b.hi    8f
    mov     x0, x20
    mov     x1, x19
    add     x2, x24, #X_TLV2
    mov     x3, #0x04
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    cmp     x0, x19
    b.ne    8f
    ldr     x9, [x24, #X_TLV2 + 8]
    ldr     x10, [x24, #X_TLV2 + 16]
    sub     x10, x10, x9
    str     x9, [x24, #X_HSIG]
    str     x10, [x24, #X_HSIG_LEN]
    ldr     x0, [x24, #X_PROTO]
    add     x1, x24, #X_PROTO_LEN
    add     x2, x24, #X_HOST_TYPE
    bl      quic_pb_key
    cbnz    x0, 8f
    ldr     x9, [x24, #X_PROTO]
    ldr     x10, [x24, #X_HOST_DATA]
    add     x9, x9, x10
    str     x9, [x24, #X_HOST_DATA]
    /* The message: "libp2p-tls-handshake:" || SubjectPublicKeyInfo. */
    ldr     x9, [x24, #X_SPKI]
    ldr     x10, [x24, #X_SPKI_END]
    sub     x21, x10, x9
    add     x20, x21, #21
    BYTELIST x23, CW_MSG, 152, x20
    add     x0, x23, #(CW_MSG + QUIC_BL_FIXED)
    adr     x1, 415f
    mov     x2, #21
    COPY_BYTES 0
    ldr     x1, [x24, #X_SPKI]
    mov     x2, x21
    COPY_BYTES 0
    ldr     x9, [x24, #X_HOST_TYPE]
    cmp     x9, #QUIC_KEY_ED25519
    b.ne    1f
    ldr     x9, [x24, #X_HOST_LEN]
    cmp     x9, #32
    b.ne    8f
    ldr     x9, [x24, #X_HSIG_LEN]
    cmp     x9, #64
    b.ne    8f
    add     x0, x23, #CW_SIG
    ldr     x1, [x24, #X_HSIG]
    mov     x2, #64
    COPY_BYTES 0
    add     x0, x23, #CW_KEY
    ldr     x1, [x24, #X_HOST_DATA]
    mov     x2, #32
    COPY_BYTES 0
    add     x0, x23, #CW_KEY
    add     x1, x23, #CW_MSG
    add     x2, x23, #CW_SIG
    add     x3, x23, #CW_VALID
    CALL_GLOBAL crypto_ed25519_verify
    b       5f
1:  ldr     x0, [x24, #X_HSIG]
    ldr     x1, [x24, #X_HSIG_LEN]
    add     x2, x23, #CW_VALID
    add     x3, x23, #CW_SIG
    DER_SIG_GET_WIRE 8f, (96 + (COPY_LOCALS + 64))
    cbnz    x0, 8f
    ldr     x9, [x23, #CW_VALID]
    cbz     x9, 8f
    add     x0, x23, #CW_MSG
    add     x1, x23, #CW_HASH
    CALL_GLOBAL crypto_sha256
    ldr     x9, [x24, #X_HOST_TYPE]
    cmp     x9, #QUIC_KEY_SECP256K1
    b.ne    2f
    ldr     x9, [x24, #X_HOST_LEN]
    cmp     x9, #33
    b.ne    8f
    add     x0, x23, #(CW_SIG + 32)
    bl      quic_low_s
    cbnz    x0, 8f
    add     x0, x23, #CW_KEY
    ldr     x1, [x24, #X_HOST_DATA]
    mov     x2, #33
    COPY_BYTES 0
    add     x0, x23, #CW_KEY
    add     x1, x23, #CW_HASH
    add     x2, x23, #CW_SIG
    add     x3, x23, #CW_VALID
    CALL_GLOBAL crypto_secp256k1_verify
    b       5f
2:  cmp     x9, #QUIC_KEY_ECDSA
    b.ne    8f
    /* An ECDSA host key: a P-256 SubjectPublicKeyInfo, read with the SPKI steps. */
    ldr     x9, [x24, #X_KIND]
    ldr     x10, [x24, #X_KEYP]
    str     x9, [x24, #X_SAVE_KIND]
    str     x10, [x24, #X_SAVE_KEYP]
    ldr     x0, [x24, #X_HOST_DATA]
    ldr     x1, [x24, #X_HOST_LEN]
    add     x1, x0, x1
    add     x2, x24, #X_TLV2
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    ldr     x9, [x24, #X_HOST_DATA]
    ldr     x10, [x24, #X_HOST_LEN]
    add     x9, x9, x10
    cmp     x0, x9
    b.ne    7f
    ldr     x0, [x24, #X_TLV2 + 8]
    ldr     x1, [x24, #X_TLV2 + 16]
    bl      quic_cert_spki
    cbz     x0, 7f
    ldr     x9, [x24, #X_KIND]
    cmp     x9, #QUIC_CERT_P256
    b.ne    7f
    add     x0, x23, #CW_KEY
    ldr     x1, [x24, #X_KEYP]
    mov     x2, #65
    COPY_BYTES 0
    ldr     x9, [x24, #X_SAVE_KIND]
    ldr     x10, [x24, #X_SAVE_KEYP]
    str     x9, [x24, #X_KIND]
    str     x10, [x24, #X_KEYP]
    add     x0, x23, #CW_KEY
    add     x1, x23, #CW_HASH
    add     x2, x23, #CW_SIG
    add     x3, x23, #CW_VALID
    CALL_GLOBAL crypto_p256_verify
    b       5f
7:  ldr     x9, [x24, #X_SAVE_KIND]
    ldr     x10, [x24, #X_SAVE_KEYP]
    str     x9, [x24, #X_KIND]
    str     x10, [x24, #X_KEYP]
    b       8f
5:  cbnz    x0, 8f
    ldr     x0, [x23, #CW_VALID]
    b       9f
8:  mov     x0, #0
9:  LEAVE   ((COPY_LOCALS + 64) + DER_SIG_WIRE_LOCALS)
END_FUNCTION quic_host_verify

/*
 * quic_cert_check(cert, len, now, info, work) -> QUIC_OK when the DER
 * certificate of len bytes meets the libp2p TLS spec at Unix time now, with
 * info filled; else QUIC_INVALID_CERT. work: CW_SIZE bytes at a multiple of 8.
 * The checks: one Certificate with nothing after it; valid at now; a P-256
 * or Ed25519 key that verifies its own signature; no unique IDs; exactly one
 * libp2p extension and only allowed critical OIDs; a host key signature
 * that verifies (quic_host_verify).
 * x19 the certificate, x20 its end, x21 now, x22 info, x23 work, x24 the context.
 */
LOCAL_FUNCTION quic_cert_check
    ENTER   (COPY_LOCALS + 64)
    mov     x19, x0
    add     x20, x0, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    add     x24, x23, #CW_CTX
    cmp     x1, #QUIC_CERT_MAX
    b.hi    8f
    mov     x0, x24
    mov     x1, #X_SIZE
    ZERO_BYTES 0
    /* Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue } */
    mov     x0, x19
    mov     x1, x20
    add     x2, x24, #X_TLV
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    cmp     x0, x20
    b.ne    8f
    ldr     x25, [x24, #X_TLV + 8]          /* position */
    str     x25, [x24, #X_TBS]
    mov     x0, x25
    mov     x1, x20
    add     x2, x24, #X_TLV2
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    str     x0, [x24, #X_TBS_END]
    ldr     x9, [x24, #X_TLV2 + 8]          /* the tbsCertificate content */
    ldr     x10, [x24, #X_TLV2 + 16]
    str     x9, [x24, #X_POS]
    str     x10, [x24, #X_END]
    mov     x25, x0
    mov     x1, x20
    add     x2, x24, #X_TLV
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    mov     x25, x0
    /* Stage the bounded DER contents in an aligned caller-owned extent. */
    ldr     x8, [x24, #X_TLV + 8]
    ldr     x9, [x24, #X_TLV + 16]
    sub     x9, x9, x8
    cmp     x9, #10
    b.eq    6f
    cmp     x9, #5
    b.ne    8f
6:  add     x0, x24, #X_TLV2
    str     x9, [x0, #16]
    mov     x10, #0
7:  ldrb    w11, [x8, x10]
    strb    w11, [x0, x10]
    add     x10, x10, #1
    cmp     x10, x9
    b.lo    7b
    add     x1, x0, #16
    add     x2, x24, #X_SIGALG
    bl      quic_cert_alg
    cbnz    x0, 8f
    ldr     x9, [x24, #X_SIGALG]
    cbz     x9, 8f
    mov     x0, x25
    mov     x1, x20
    add     x2, x24, #X_TLV
    mov     x3, #0x03
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    cmp     x0, x20
    b.ne    8f
    ldr     x9, [x24, #X_TLV + 8]
    ldr     x10, [x24, #X_TLV + 16]
    cmp     x9, x10
    b.hs    8f
    ldrb    w11, [x9]
    cbnz    w11, 8f
    add     x9, x9, #1
    sub     x10, x10, x9
    str     x9, [x24, #X_SIG]
    str     x10, [x24, #X_SIG_LEN]
    /* tbsCertificate */
    ldr     x25, [x24, #X_POS]
    ldr     x26, [x24, #X_END]
    mov     x0, x25
    mov     x1, x26
    add     x2, x24, #X_TLV
    DER_NEXT_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    ldr     x9, [x24, #X_TLV]
    cmp     x9, #0xA0                       /* version, optional */
    b.ne    1f
    ldr     x25, [x24, #X_TLV + 16]
1:  mov     x0, x25                         /* serialNumber */
    mov     x1, x26
    add     x2, x24, #X_TLV
    mov     x3, #0x02
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    mov     x1, x26                         /* signature */
    add     x2, x24, #X_TLV
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    mov     x1, x26                         /* issuer */
    add     x2, x24, #X_TLV
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    mov     x1, x26                         /* validity */
    add     x2, x24, #X_TLV2
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    mov     x25, x0
    ldr     x0, [x24, #X_TLV2 + 8]
    ldr     x1, [x24, #X_TLV2 + 16]
    add     x2, x24, #X_TLV
    DER_NEXT_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    ldr     x0, [x24, #X_TLV]
    ldr     x1, [x24, #X_TLV + 8]
    ldr     x2, [x24, #X_TLV + 16]
    sub     x2, x2, x1
    bl      quic_der_time
    cmn     x0, #1
    b.eq    8f
    cmp     x21, x0                         /* not before */
    b.lt    8f
    ldr     x0, [x24, #X_TLV + 16]
    ldr     x1, [x24, #X_TLV2 + 16]
    add     x2, x24, #X_TLV
    DER_NEXT_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    ldr     x9, [x24, #X_TLV + 16]
    ldr     x10, [x24, #X_TLV2 + 16]
    cmp     x9, x10
    b.ne    8f
    ldr     x0, [x24, #X_TLV]
    ldr     x1, [x24, #X_TLV + 8]
    ldr     x2, [x24, #X_TLV + 16]
    sub     x2, x2, x1
    bl      quic_der_time
    cmn     x0, #1
    b.eq    8f
    cmp     x21, x0                         /* not after */
    b.gt    8f
    mov     x0, x25                         /* subject */
    mov     x1, x26
    add     x2, x24, #X_TLV
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    mov     x25, x0
    str     x25, [x24, #X_SPKI]             /* subjectPublicKeyInfo */
    mov     x1, x26
    add     x2, x24, #X_TLV2
    mov     x3, #0x30
    DER_TAKE_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    str     x0, [x24, #X_SPKI_END]
    mov     x25, x0
    ldr     x0, [x24, #X_TLV2 + 8]
    ldr     x1, [x24, #X_TLV2 + 16]
    bl      quic_cert_spki
    cbz     x0, 8f
2:  cmp     x25, x26                        /* issuerUniqueID, subjectUniqueID, extensions */
    b.hs    3f
    mov     x0, x25
    mov     x1, x26
    add     x2, x24, #X_TLV2
    DER_NEXT_LEGACY (96 + COPY_LOCALS)
    cbz     x0, 8f
    ldr     x9, [x24, #X_TLV2]
    cmp     x9, #0xA3
    b.ne    8f
    ldr     x9, [x24, #X_EXT]
    cbnz    x9, 8f
    ldr     x0, [x24, #X_TLV2 + 8]
    ldr     x1, [x24, #X_TLV2 + 16]
    mov     x25, x1                         /* after the extensions */
    bl      quic_cert_exts
    cbz     x0, 8f
    ldr     x9, [x24, #X_EXT]
    cbz     x9, 8f
    b       2b
3:  ldr     x9, [x24, #X_EXT]
    cbz     x9, 8f
    ldr     x9, [x24, #X_KIND]
    ldr     x10, [x24, #X_SIGALG]
    cmp     x9, x10
    b.ne    8f
    bl      quic_cert_selfsig
    cbz     x0, 8f
    bl      quic_host_verify
    cbz     x0, 8f
    /* CertInfo */
    add     x0, x22, #8
    mov     x1, #(QUIC_CI_FIXED - 8)
    ZERO_BYTES 0
    ldr     x9, [x24, #X_KIND]
    str     x9, [x22, #QUIC_CI_KIND]
    add     x0, x22, #QUIC_CI_KEY
    ldr     x1, [x24, #X_KEYP]
    mov     x2, #65
    cmp     x9, #QUIC_CERT_P256
    mov     x3, #32
    csel    x2, x2, x3, eq
    COPY_BYTES 0
    ldr     x2, [x24, #X_PROTO_LEN]
    str     x2, [x22, #QUIC_CI_HOST_LEN]
    add     x0, x22, #QUIC_CI_HOST
    ldr     x1, [x24, #X_PROTO]
    COPY_BYTES 0
    mov     x0, #QUIC_OK
    b       9f
8:  mov     x0, #QUIC_INVALID_CERT
9:  LEAVE   (COPY_LOCALS + 64)
END_FUNCTION quic_cert_check

/*
 * quic_cert_verify(cert, now, scratch, info) -> status: quic_cert_check of a
 * ByteList certificate at the Unix time at now. The scratch: its size,
 * then the work area.
 */
FUNCTION quic_cert_verify
    ENTER   0
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    ldr     x9, [x21]
    MOV64   x10, QUIC_CERT_SCRATCH
    mov     x0, #QUIC_BUFFER_TOO_SMALL
    cmp     x9, x10
    b.lo    9f
    ldr     x9, [x22]
    cmp     x9, #QUIC_CI_FIXED
    b.lo    9f
    ldr     x0, [x19, #QUIC_BL_OFFSET]
    add     x0, x19, x0
    ldr     x1, [x19, #QUIC_BL_COUNT]
    ldr     x2, [x20]
    mov     x3, x22
    add     x4, x21, #8
    bl      quic_cert_check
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
    ldr     x5, [x1, #QUIC_DER_WRAP_SRC_OFFSET]
    add     x0, x0, x5
    ldr     x5, [x1, #QUIC_DER_WRAP_DST_OFFSET]
    add     x2, x2, x5
    ldr     x4, [x1, #QUIC_DER_WRAP_COUNT]
    ldrb    w5, [x1, #QUIC_DER_WRAP_TAG]
    mov     x6, x2
    strb    w5, [x2], #1
    cmp     x4, #128
    b.lo    1f
    cmp     x4, #256
    b.lo    2f
    mov     w5, #0x82
    strb    w5, [x2], #1
    lsr     x5, x4, #8
    strb    w5, [x2], #1
    b       1f
2:  mov     w5, #0x81
    strb    w5, [x2], #1
1:  strb    w4, [x2], #1
    sub     x6, x2, x6
    add     x6, x6, x4
    str     x6, [x3]
    cbz     x4, 4f
3:  ldrb    w5, [x0], #1
    strb    w5, [x2], #1
    subs    x4, x4, #1
    b.ne    3b
4:  mov     x0, #0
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
 * x19 area A, x20 area B, x21 length, x22 the key type.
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
    strb    w1, [sp, #(CB_WRAP + QUIC_DER_WRAP_TAG)]
    str     x3, [sp, #(CB_WRAP + QUIC_DER_WRAP_COUNT)]
    and     x5, x2, #7
    str     x5, [sp, #(CB_WRAP + QUIC_DER_WRAP_SRC_OFFSET)]
    str     x0, [sp, #CB_WRAP_CURSOR]
    and     x5, x0, #7
    str     x5, [sp, #(CB_WRAP + QUIC_DER_WRAP_DST_OFFSET)]
    and     x5, x0, #-8
    and     x0, x2, #-8
    mov     x2, x5
    add     x1, sp, #CB_WRAP
    add     x3, sp, #CB_WRAP_WRITTEN
    bl      quic_der_wrap
    ldr     x0, [sp, #CB_WRAP_WRITTEN]
    ldr     x5, [sp, #CB_WRAP_CURSOR]
    add     x0, x0, x5
.endm

LOCAL_FUNCTION quic_cert_build
    ENTER   COPY_LOCALS, CB_FRAME
    add     x19, sp, #CB_A
    add     x20, sp, #CB_B
    ldr     x22, [x27, #(ST_CONFIG + QUIC_CFG_KEY_TYPE)]
    add     x0, x27, #ST_CERT_PRIV
    add     x1, sp, #CB_PUB
    CALL_GLOBAL crypto_p256_public_key
    /* The message the host key signs: the prefix, then the SPKI. */
    mov     x9, #112
    BYTELIST sp, CB_MSG, 136, x9
    add     x0, sp, #(CB_MSG + QUIC_BL_FIXED)
    adr     x1, 415f
    mov     x2, #21
    COPY_BYTES 0, CB_FRAME
    adr     x1, 417f
    mov     x2, #26
    COPY_BYTES 0, CB_FRAME
    add     x1, sp, #CB_PUB
    mov     x2, #65
    COPY_BYTES 0, CB_FRAME
    cmp     x22, #QUIC_KEY_ED25519
    b.ne    1f
    add     x0, x27, #(ST_CONFIG + QUIC_CFG_KEY)
    add     x1, sp, #CB_MSG
    add     x2, sp, #CB_SIG
    CALL_GLOBAL crypto_ed25519_sign
    add     x0, sp, #CB_DER
    add     x1, sp, #CB_SIG
    mov     x2, #64
    COPY_BYTES 0, CB_FRAME
    mov     x21, #64
    b       2f
1:  add     x0, sp, #CB_MSG
    add     x1, sp, #CB_HASH
    CALL_GLOBAL crypto_sha256
    add     x0, x27, #(ST_CONFIG + QUIC_CFG_KEY)
    add     x1, sp, #CB_HASH
    add     x2, sp, #CB_SIG
    CALL_GLOBAL crypto_secp256k1_sign
    add     x0, sp, #CB_SIG
    add     x1, sp, #CB_DER
    add     x2, sp, #CB_HASH
    bl      quic_der_sig_put
    ldr     x21, [sp, #CB_HASH]
2:  /* SignedKey ::= SEQUENCE { publicKey OCTET STRING, signature OCTET STRING } */
    mov     x0, x19
    mov     x1, #0x04
    add     x2, x27, #ST_HOST_PROTO
    ldr     x3, [x27, #ST_HOST_PROTO_LEN]
    CERT_DER_APPEND
    mov     x1, #0x04
    add     x2, sp, #CB_DER
    mov     x3, x21
    CERT_DER_APPEND
    sub     x3, x0, x19
    mov     x0, x20
    mov     x1, #0x30
    mov     x2, x19
    CERT_DER_APPEND                   /* B: SignedKey */
    sub     x21, x0, x20
    /* Extension ::= SEQUENCE { extnID, extnValue OCTET STRING } */
    mov     x0, x19
    mov     x1, #0x06
    adr     x2, 414f
    mov     x3, #10
    CERT_DER_APPEND
    mov     x1, #0x04
    mov     x2, x20
    mov     x3, x21
    CERT_DER_APPEND
    sub     x3, x0, x19
    mov     x0, x20
    mov     x1, #0x30
    mov     x2, x19
    CERT_DER_APPEND                   /* B: Extension */
    sub     x3, x0, x20
    mov     x0, x19
    mov     x1, #0x30
    mov     x2, x20
    CERT_DER_APPEND                   /* A: Extensions */
    sub     x3, x0, x19
    mov     x0, x20
    mov     x1, #0xA3
    mov     x2, x19
    CERT_DER_APPEND                   /* B: [3] Extensions */
    sub     x21, x0, x20
    /* tbsCertificate: the template, the serial, the key, then [3]. */
    mov     x0, x19
    adr     x1, 416f
    mov     x2, #5
    COPY_BYTES 0, CB_FRAME
    mov     w9, #0x02
    strb    w9, [x0], #1
    mov     w9, #8
    strb    w9, [x0], #1
    mov     x23, x0
    mov     x1, #8
    bl      quic_random
    ldrb    w9, [x23]
    and     w9, w9, #0x3F
    orr     w9, w9, #0x40                   /* a positive INTEGER with no leading zero */
    strb    w9, [x23]
    add     x0, x23, #8
    adr     x1, 418f
    mov     x2, #(12 + 34 + 34 + 34)
    COPY_BYTES 0, CB_FRAME
    adr     x1, 417f
    mov     x2, #26
    COPY_BYTES 0, CB_FRAME
    add     x1, sp, #CB_PUB
    mov     x2, #65
    COPY_BYTES 0, CB_FRAME
    mov     x1, x20
    mov     x2, x21
    COPY_BYTES 0, CB_FRAME
    sub     x3, x0, x19
    mov     x0, x20
    mov     x1, #0x30
    mov     x2, x19
    CERT_DER_APPEND                   /* B: tbsCertificate */
    sub     x21, x0, x20
    /* signatureValue: ECDSA P-256 over the SHA-256 of tbsCertificate. */
    sub     x9, x20, #QUIC_BL_FIXED         /* a ByteList header before B: in A, unused now */
    mov     x10, #(512 + QUIC_BL_FIXED)
    str     x10, [x9, #QUIC_BL_SIZE]
    mov     x10, #QUIC_BL_FIXED
    str     x10, [x9, #QUIC_BL_OFFSET]
    str     x21, [x9, #QUIC_BL_COUNT]
    mov     x0, x9
    add     x1, sp, #CB_HASH
    CALL_GLOBAL crypto_sha256
    add     x0, x27, #ST_CERT_PRIV
    add     x1, sp, #CB_HASH
    add     x2, sp, #CB_SIG
    CALL_GLOBAL crypto_p256_sign
    mov     w9, #0
    strb    w9, [sp, #(CB_DER + 7)]
    add     x0, sp, #CB_SIG
    add     x1, sp, #(CB_DER + 8)
    add     x2, sp, #CB_HASH
    bl      quic_der_sig_put
    ldr     x0, [sp, #CB_HASH]
    add     x22, x0, #1                     /* the BIT STRING content */
    /* Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue } */
    mov     x0, x19
    mov     x1, x20
    mov     x2, x21
    COPY_BYTES 0, CB_FRAME
    adr     x1, 418f
    mov     x2, #12
    COPY_BYTES 0, CB_FRAME
    mov     x1, #0x03
    add     x2, sp, #(CB_DER + 7)
    mov     x3, x22
    CERT_DER_APPEND
    sub     x3, x0, x19
    add     x0, x27, #ST_CERT
    mov     x1, #0x30
    mov     x2, x19
    CERT_DER_APPEND
    add     x9, x27, #ST_CERT
    sub     x9, x0, x9
    str     x9, [x27, #ST_CERT_LEN]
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

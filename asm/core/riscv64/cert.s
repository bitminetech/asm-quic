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
    .option push
    .option norvc
    ld      t0, 8(a1)
    add     a0, a0, t0
    ld      a3, 0(a1)
    li      a7, 2
    bltu    a3, a7, 8f
    lbu     a4, 0(a0)
    beqz    a4, 8f
    andi    a7, a4, 0x1f
    li      a6, 0x1f
    beq     a7, a6, 8f
    lbu     a5, 1(a0)
    li      a6, 2
    li      a7, 0x80
    bltu    a5, a7, 1f
    li      a7, 0x81
    beq     a5, a7, 2f
    li      a7, 0x82
    bne     a5, a7, 8f
    li      a7, 4
    bltu    a3, a7, 8f
    lbu     a5, 2(a0)
    beqz    a5, 8f
    lbu     a7, 3(a0)
    slli    a5, a5, 8
    or      a5, a5, a7
    li      a6, 4
    j       1f
2:  li      a7, 3
    bltu    a3, a7, 8f
    lbu     a5, 2(a0)
    li      a7, 0x80
    bltu    a5, a7, 8f
    li      a6, 3
1:  add     a7, a6, a5
    bltu    a3, a7, 8f
    sd      a4, QUIC_DER_TLV_TAG(a2)
    sd      a6, QUIC_DER_TLV_START(a2)
    sd      a7, QUIC_DER_TLV_STOP(a2)
    li      a0, QUIC_OK
    ret
8:  li      a0, QUIC_INVALID_ARGUMENT
    ret
    .option pop
END_FUNCTION quic_der_next

/* The cursor and end lie in the enclosing certificate buffer. Its
 * aligned backing range also covers the bytes before the certificate cursor
 * in TLS. Borrow the aligned window through end and store its DER offset.
 */
.macro DER_NEXT_LEGACY slot
    bltu    a1, a0, 91f
    sub     a3, a1, a0
    andi    a4, a0, 7
    sd      a3, \slot(sp)
    sd      a4, (\slot + 8)(sp)
    sd      a0, (\slot + 16)(sp)
    sd      a2, (\slot + 24)(sp)
    sub     a0, a0, a4
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 32)
    call    quic_der_next
    bnez    a0, 91f
    ld      a3, (\slot + 16)(sp)
    ld      a2, (\slot + 24)(sp)
    ld      a4, (\slot + 32 + QUIC_DER_TLV_TAG)(sp)
    ld      a5, (\slot + 32 + QUIC_DER_TLV_START)(sp)
    ld      a6, (\slot + 32 + QUIC_DER_TLV_STOP)(sp)
    add     a5, a3, a5
    add     a6, a3, a6
    sd      a4, 0(a2)
    sd      a5, 8(a2)
    sd      a6, 16(a2)
    li      a0, 1
    j       92f
91: li      a0, 0
92:
.endm

/* quic_der_take(base, tag, extent, tlv) reads a canonical DER header of tag.
 * extent holds the byte count and byte offset from the aligned base.
 * The output uses offsets relative to the DER cursor.
 */
LOCAL_FUNCTION quic_der_take
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t0, 8(a2)
    add     a0, a0, t0
    mv      t1, a3
    ld      a3, 0(a2)
    mv      a2, t1
    li      a7, 2
    bltu    a3, a7, 8f
    lbu     a4, 0(a0)
    beqz    a4, 8f
    andi    a7, a4, 0x1f
    li      a6, 0x1f
    beq     a7, a6, 8f
    ld      t0, 0(a1)
    bne     a4, t0, 8f
    lbu     a5, 1(a0)
    li      a6, 2
    li      a7, 0x80
    bltu    a5, a7, 1f
    li      a7, 0x81
    beq     a5, a7, 2f
    li      a7, 0x82
    bne     a5, a7, 8f
    li      a7, 4
    bltu    a3, a7, 8f
    lbu     a5, 2(a0)
    beqz    a5, 8f
    lbu     a7, 3(a0)
    slli    a5, a5, 8
    or      a5, a5, a7
    li      a6, 4
    j       1f
2:  li      a7, 3
    bltu    a3, a7, 8f
    lbu     a5, 2(a0)
    li      a7, 0x80
    bltu    a5, a7, 8f
    li      a6, 3
1:  add     a7, a6, a5
    bltu    a3, a7, 8f
    sd      a4, QUIC_DER_TLV_TAG(a2)
    sd      a6, QUIC_DER_TLV_START(a2)
    sd      a7, QUIC_DER_TLV_STOP(a2)
    li      a0, QUIC_OK
    ret
8:  li      a0, QUIC_INVALID_ARGUMENT
    ret
    .option pop
END_FUNCTION quic_der_take

/* Borrow the aligned window through end as with DER_NEXT_LEGACY.
 * The 64-byte caller slot holds extent, cursor, output pointer, tag and TLV.
 */
.macro DER_TAKE_LEGACY slot
    bltu    a1, a0, 90f
    sub     a4, a1, a0
    andi    a5, a0, 7
    sd      a4, \slot(sp)
    sd      a5, (\slot + 8)(sp)
    sd      a0, (\slot + 16)(sp)
    sd      a2, (\slot + 24)(sp)
    sd      a3, (\slot + 32)(sp)
    sub     a0, a0, a5
    addi    a1, sp, (\slot + 32)
    addi    a2, sp, \slot
    addi    a3, sp, (\slot + 40)
    call    quic_der_take
    bnez    a0, 90f
    ld      a3, (\slot + 16)(sp)
    ld      a2, (\slot + 24)(sp)
    ld      a4, (\slot + 40)(sp)
    ld      a5, (\slot + 48)(sp)
    ld      a0, (\slot + 56)(sp)
    add     a5, a3, a5
    add     a0, a3, a0
    sd      a4, 0(a2)
    sd      a5, 8(a2)
    sd      a0, 16(a2)
    j       91f
90:  li      a0, 0
91:
.endm

/* quic_bytes_is(p, n, q, m, equal) -> status.
 * The length and result words are aligned. Equal lengths use quic_equal's
 * full-span comparison with the original return address. */
LOCAL_FUNCTION quic_bytes_is
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t0, 0(a1)
    ld      t1, 0(a3)
    bne     t0, t1, 1f
    mv      t0, a1
    mv      a1, a2
    mv      a2, t0
    mv      a3, a4
    j       quic_equal
1:  sd      zero, 0(a4)
    li      a0, 0
    ret
    .option pop
END_FUNCTION quic_bytes_is

/* Pass the two length words and the result word in private caller storage. */
.macro BYTES_IS slot
    sd      a1, \slot(sp)
    sd      a3, (\slot + 8)(sp)
    addi    a1, sp, \slot
    addi    a3, sp, (\slot + 8)
    addi    a4, sp, (\slot + 16)
    call    quic_bytes_is
    ld      a0, (\slot + 16)(sp)
.endm

/* quic_der_digits(p, n, number) -> status.
 * n points to the accessible byte count. number receives the decimal word
 * or the all-ones word for malformed input. Status is always zero.
 */
LOCAL_FUNCTION quic_der_digits
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    li      a3, 0
    li      a5, 10
    li      a6, 9
1:  beqz    a1, 2f
    lbu     a4, 0(a0)
    addi    a4, a4, -48
    bltu    a6, a4, 8f
    mul     a3, a3, a5
    add     a3, a3, a4
    addi    a0, a0, 1
    addi    a1, a1, -1
    j       1b
8:  li      a3, -1
2:  sd      a3, 0(a2)
    li      a0, 0
    ret
END_FUNCTION quic_der_digits

/* Stage exactly one wire field and pass three separate aligned buffers. */
.macro DER_TIME_DIGITS count
    lbu     t0, 0(a0)
    sb      t0, FL + 16(sp)
    lbu     t0, 1(a0)
    sb      t0, FL + 17(sp)
    .if \count == 4
    lbu     t0, 2(a0)
    sb      t0, FL + 18(sp)
    lbu     t0, 3(a0)
    sb      t0, FL + 19(sp)
    .endif
    addi    a0, sp, FL + 16
    li      a1, \count
    sd      a1, FL(sp)
    addi    a1, sp, FL
    addi    a2, sp, FL + 8
    call    quic_der_digits
    ld      a0, FL + 8(sp)
.endm

/*
 * quic_der_time(tag, p, n) -> the Unix time in seconds of a UTCTime
 * YYMMDDHHMMSSZ (years 1950 to 2049) or a GeneralizedTime YYYYMMDDHHMMSSZ
 * (RFC 5280 section 4.1.2.5), as a signed number; or the NONE value
 * (all ones) when the time is malformed.
 * s1 p, s2 the year, s3 month, s4 day, s5 seconds of the day.
 */
LOCAL_FUNCTION quic_der_time
    ENTER   32
    mv      s1, a1
    li      t0, 0x17
    beq     a0, t0, 1f
    li      t0, 0x18
    bne     a0, t0, 8f
    li      t0, 15
    bne     a2, t0, 8f
    lbu     t1, 14(s1)
    li      t0, 'Z'
    bne     t1, t0, 8f
    mv      a0, s1
    DER_TIME_DIGITS 4
    li      t0, -1
    beq     a0, t0, 8f
    mv      s2, a0
    addi    s1, s1, 4
    j       2f
1:  li      t0, 13
    bne     a2, t0, 8f
    lbu     t1, 12(s1)
    li      t0, 'Z'
    bne     t1, t0, 8f
    mv      a0, s1
    DER_TIME_DIGITS 2
    li      t0, -1
    beq     a0, t0, 8f
    addi    s2, a0, 1900
    li      t0, 50
    bgeu    a0, t0, 3f
    addi    s2, a0, 2000
3:  addi    s1, s1, 2
2:  mv      a0, s1                          # MM
    DER_TIME_DIGITS 2
    addi    s3, a0, -1
    li      t0, 11
    bltu    t0, s3, 8f
    addi    s3, s3, 1
    addi    a0, s1, 2                       # DD
    DER_TIME_DIGITS 2
    addi    s4, a0, -1
    li      t0, 30
    bltu    t0, s4, 8f
    addi    s4, s4, 1
    addi    a0, s1, 4                       # HH
    DER_TIME_DIGITS 2
    li      t0, 23
    bltu    t0, a0, 8f
    li      t1, 3600
    mul     s5, a0, t1
    addi    a0, s1, 6                       # MM
    DER_TIME_DIGITS 2
    li      t0, 59
    bltu    t0, a0, 8f
    li      t1, 60
    mul     t1, a0, t1
    add     s5, s5, t1
    addi    a0, s1, 8                       # SS
    DER_TIME_DIGITS 2
    li      t0, 60
    bltu    t0, a0, 8f
    add     s5, s5, a0
    /* Days from 1970-01-01 (H. Hinnant's days_from_civil), for years 0 and later. */
    li      t0, 2
    bltu    t0, s3, 4f
    addi    s2, s2, -1                      # y
4:  li      t0, 400
    divu    t1, s2, t0                      # era
    mul     t2, t1, t0
    sub     t2, s2, t2                      # yoe
    addi    t3, s3, 9
    li      t0, 12
    remu    t3, t3, t0                      # mp = (m + 9) mod 12
    li      t0, 153
    mul     t3, t3, t0
    addi    t3, t3, 2
    li      t0, 5
    divu    t3, t3, t0
    add     t3, t3, s4
    addi    t3, t3, -1                      # doy
    li      t0, 365
    mul     t4, t2, t0
    srli    t5, t2, 2
    add     t4, t4, t5
    li      t0, 100
    divu    t5, t2, t0
    sub     t4, t4, t5
    add     t4, t4, t3                      # doe
    li      t0, 146097
    mul     t5, t1, t0
    add     t5, t5, t4
    li      t0, 719468
    sub     t5, t5, t0                      # days, signed
    li      t0, 86400
    mul     a0, t5, t0
    add     a0, a0, s5
    j       9f
8:  li      a0, -1
9:  LEAVE   32
END_FUNCTION quic_der_time

/* ---------------------------------------------------------------- ECDSA signatures in DER */

/*
 * quic_der_int_get(input, bounds, next, magnitude) -> status.
 * Bounds words are input count, start offset, next capacity and magnitude capacity.
 * A zero next offset reports invalid DER. Validate all fields before publication.
 */
LOCAL_FUNCTION quic_der_int_get
    .option push
    .option norvc
    ld      t0, 16(a1)
    li      t1, 8
    bltu    t0, t1, 9f
    ld      t0, 24(a1)
    li      t1, 32
    bltu    t0, t1, 9f
    ld      a4, 8(a1)
    ld      a5, 0(a1)
    bltu    a5, a4, 8f
    sub     a5, a5, a4
    li      t0, 3
    bltu    a5, t0, 8f
    add     a0, a0, a4
    lbu     t0, 0(a0)
    li      t1, 2
    bne     t0, t1, 8f
    lbu     a6, 1(a0)
    beqz    a6, 8f
    li      t0, 33
    bltu    t0, a6, 8f
    addi    a5, a5, -2
    bltu    a5, a6, 8f
    addi    a0, a0, 2
    lbu     t0, 0(a0)
    li      t1, 128
    bgeu    t0, t1, 8f
    bnez    t0, 1f
    li      t2, 1
    beq     a6, t2, 8f
    lbu     t0, 1(a0)
    bltu    t0, t1, 8f
    j       2f
1:  li      t0, 32
    bltu    t0, a6, 8f
2:  add     a4, a4, a6
    addi    a4, a4, 2
    sd      a4, 0(a2)
    li      t0, 33
    bne     a6, t0, 3f
    addi    a0, a0, 1
    addi    a6, a6, -1
3:  li      a5, 32
    sub     a5, a5, a6
    beqz    a5, 5f
4:  sb      zero, 0(a3)
    addi    a3, a3, 1
    addi    a5, a5, -1
    bnez    a5, 4b
5:  lbu     t0, 0(a0)
    sb      t0, 0(a3)
    addi    a0, a0, 1
    addi    a3, a3, 1
    addi    a6, a6, -1
    bnez    a6, 5b
    li      a0, 0
    ret
8:  sd      zero, 0(a2)
    li      a0, 0
    ret
9:  li      a0, 1
    ret
    .option pop
END_FUNCTION quic_der_int_get

/* input, bounds (count, found capacity, signature capacity), found, signature */
LOCAL_FUNCTION quic_der_sig_get
    .option push
    .option norvc
    addi    sp, sp, -80
    UNWIND_ALLOC 80
    sd      ra, 64(sp)
    UNWIND_SAVE ra, 64
    UNWIND_END_PROLOGUE
    ld      t0, 8(a1)
    li      t1, 8
    bltu    t0, t1, 7f
    ld      t0, 16(a1)
    li      t1, 64
    bltu    t0, t1, 7f
    sd      a0, 40(sp)
    sd      a2, 48(sp)
    sd      a3, 56(sp)
    ld      t0, 0(a1)
    li      t1, 8
    bltu    t0, t1, 8f
    li      t1, 72
    bltu    t1, t0, 8f
    lbu     t1, 0(a0)
    li      t2, 0x30
    bne     t1, t2, 8f
    lbu     t1, 1(a0)
    addi    t2, t0, -2
    bne     t1, t2, 8f
    sd      t0, 0(sp)
    li      t0, 2
    sd      t0, 8(sp)
    li      t0, 8
    sd      t0, 16(sp)
    li      t0, 32
    sd      t0, 24(sp)
    mv      a1, sp
    addi    a2, sp, 32
    call    quic_der_int_get
    ld      t0, 32(sp)
    beqz    t0, 8f
    sd      t0, 8(sp)
    ld      a0, 40(sp)
    mv      a1, sp
    addi    a2, sp, 32
    ld      a3, 56(sp)
    addi    a3, a3, 32
    call    quic_der_int_get
    ld      t0, 32(sp)
    ld      t1, 0(sp)
    bne     t0, t1, 8f
    li      t0, 1
    j       9f
7:  li      a0, 1
    j       6f
8:  li      t0, 0
9:  ld      a2, 48(sp)
    sd      t0, 0(a2)
    li      a0, 0
6:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 64(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION quic_der_sig_get

/* Stage a possibly unaligned wire slice for the aligned DER reader. */
.set DER_SIG_WIRE_LOCALS, 96
.macro DER_SIG_GET_WIRE reject, offset
    li      t0, 8
    bltu    a1, t0, \reject
    li      t1, 72
    bltu    t1, a1, \reject
    sd      a1, \offset(sp)
    sd      t0, (\offset + 8)(sp)
    li      t0, 64
    sd      t0, (\offset + 16)(sp)
    addi    t0, sp, (\offset + 24)
    addi    t1, a0, 0
    add     t2, a0, a1
1:  lbu     t3, 0(t1)
    sb      t3, 0(t0)
    addi    t1, t1, 1
    addi    t0, t0, 1
    bltu    t1, t2, 1b
    addi    a0, sp, (\offset + 24)
    addi    a1, sp, \offset
    call    quic_der_sig_get
.endm

/* quic_der_int_put(src, dst, written) -> status. The three extents are 32, 35 and 8 bytes. */
LOCAL_FUNCTION quic_der_int_put
    UNWIND_END_PROLOGUE
    li      a3, 32
    li      a6, 1
1:  lbu     a4, 0(a0)
    beq     a3, a6, 2f
    bnez    a4, 2f
    addi    a0, a0, 1
    addi    a3, a3, -1
    j       1b
2:  li      a5, 2
    sb      a5, 0(a1)
    mv      a5, a3
    li      a6, 128
    bltu    a4, a6, 3f
    sb      zero, 2(a1)
    addi    a5, a5, 1
    sb      a5, 1(a1)
    addi    a1, a1, 3
    j       4f
3:  sb      a5, 1(a1)
    addi    a1, a1, 2
4:  addi    a5, a5, 2
    sd      a5, 0(a2)
5:  lbu     a4, 0(a0)
    sb      a4, 0(a1)
    addi    a0, a0, 1
    addi    a1, a1, 1
    addi    a3, a3, -1
    bnez    a3, 5b
    li      a0, 0
    ret
END_FUNCTION quic_der_int_put

/* quic_der_sig_put(src, dst, written) -> status. The extents are 64, 72 and 8 bytes. */
LOCAL_FUNCTION quic_der_sig_put
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 40(sp)
    UNWIND_SAVE ra, 40
    UNWIND_END_PROLOGUE
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    addi    a1, a1, 2
    addi    a2, sp, 24
    call    quic_der_int_put
    ld      a0, 0(sp)
    addi    a0, a0, 32
    ld      a1, 8(sp)
    ld      a3, 24(sp)
    addi    a1, a1, 2
    add     a1, a1, a3
    addi    a2, sp, 32
    call    quic_der_int_put
    ld      a0, 24(sp)
    ld      a3, 32(sp)
    add     a0, a0, a3
    ld      a1, 8(sp)
    li      a3, 0x30
    sb      a3, 0(a1)
    sb      a0, 1(a1)
    addi    a0, a0, 2
    ld      a2, 16(sp)
    sd      a0, 0(a2)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 40(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_der_sig_put

/*
 * quic_low_s(s): normalize the 32-byte big-endian signature scalar in
 * place, returning QUIC_INVALID_ARGUMENT for zero or s >= n.
 */
LOCAL_FUNCTION quic_low_s
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    .option norelax
    ld      a1, 0(a0)
    ld      a2, 8(a0)
    ld      a3, 16(a0)
    ld      a4, 24(a0)
    or      a1, a1, a2
    or      a1, a1, a3
    or      a1, a1, a4
    beqz    a1, 8f
    lla     a1, 420f                        # n / 2
    li      a2, 0
1:  li      t0, 32
    bgeu    a2, t0, 9f                      # equal: not above
    add     a6, a0, a2
    lbu     a3, 0(a6)
    add     a6, a1, a2
    lbu     a4, 0(a6)
    bltu    a4, a3, 2f                      # above
    bltu    a3, a4, 9f                      # below
    addi    a2, a2, 1
    j       1b
2:  lla     a1, 421f                        # reject s >= n before storing
    li      a2, 0
4:  bgeu    a2, t0, 8f
    add     a6, a0, a2
    lbu     a3, 0(a6)
    add     a6, a1, a2
    lbu     a4, 0(a6)
    bltu    a4, a3, 8f
    bltu    a3, a4, 5f
    addi    a2, a2, 1
    j       4b
5:                                          # s = n - s, from the last byte
    li      a2, 31
    li      a5, 0                           # borrow
3:  add     a6, a0, a2
    lbu     a3, 0(a6)
    add     a7, a1, a2
    lbu     a4, 0(a7)
    sub     a4, a4, a3
    sub     a4, a4, a5
    sltz    a5, a4
    sb      a4, 0(a6)
    addi    a2, a2, -1
    bgez    a2, 3b
9:  li      a0, QUIC_OK
    ret
8:  li      a0, QUIC_INVALID_ARGUMENT
    ret
    .option pop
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
    .option push
    .option norvc
    ld      t0, 0(a1)
    li      a3, 0
    li      t1, 10
    bne     t0, t1, 7f
    ld      t2, 0(a0)
    li      t1, 0x043dce48862a0806
    bne     t2, t1, 9f
    lhu     t2, 8(a0)
    li      t1, 0x0203
    bne     t2, t1, 9f
    li      a3, QUIC_CERT_P256
    j       9f
7:  li      t1, 5
    bne     t0, t1, 9f
    lwu     t2, 0(a0)
    li      t1, 0x652b0306
    bne     t2, t1, 9f
    lbu     t2, 4(a0)
    li      t1, 0x70
    bne     t2, t1, 9f
    li      a3, QUIC_CERT_ED25519
9:  sd      a3, 0(a2)
    li      a0, 0
    ret
    .option pop
END_FUNCTION quic_cert_alg

/*
 * quic_cert_spki(p, end) -> 1 when the SubjectPublicKeyInfo content at p is a
 * P-256 key (id-ecPublicKey, prime256v1, 65 bytes from 0x04) or an Ed25519
 * key (32 bytes); X_KIND and X_KEYP get its kind and bytes. Else 0.
 * s6 the context; s1 the end, s2 the end of the AlgorithmIdentifier.
 */
LOCAL_FUNCTION quic_cert_spki
    ENTER   (32 + 64)
    mv      s1, a1
    addi    a2, s6, X_TLV
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + 32)
    beqz    a0, 8f
    mv      s3, a0                          # after the AlgorithmIdentifier
    ld      s4, (X_TLV + 8)(s6)
    ld      s2, (X_TLV + 16)(s6)
    mv      a0, s4
    mv      a1, s2
    addi    a2, s6, X_TLV
    li      a3, 0x06
    DER_TAKE_LEGACY (FL + 32)
    beqz    a0, 8f
    mv      s4, a0                          # after the OID
    ld      a0, (X_TLV + 8)(s6)
    ld      a1, (X_TLV + 16)(s6)
    sub     a1, a1, a0
    lla     a2, 412f
    li      a3, 7
    BYTES_IS (FL)
    bnez    a0, 1f
    ld      a0, (X_TLV + 8)(s6)
    ld      a1, (X_TLV + 16)(s6)
    sub     a1, a1, a0
    lla     a2, 411f
    li      a3, 3
    BYTES_IS (FL)
    beqz    a0, 8f
    bne     s4, s2, 8f                      # Ed25519: no parameters
    li      s5, QUIC_CERT_ED25519
    li      s7, 33
    j       2f
1:  mv      a0, s4                          # id-ecPublicKey: the curve
    mv      a1, s2
    addi    a2, s6, X_TLV
    li      a3, 0x06
    DER_TAKE_LEGACY (FL + 32)
    bne     a0, s2, 8f
    ld      a0, (X_TLV + 8)(s6)
    sub     a1, s2, a0
    lla     a2, 413f
    li      a3, 8
    BYTES_IS (FL)
    beqz    a0, 8f
    li      s5, QUIC_CERT_P256
    li      s7, 66
2:  mv      a0, s3                          # the BIT STRING
    mv      a1, s1
    addi    a2, s6, X_TLV
    li      a3, 0x03
    DER_TAKE_LEGACY (FL + 32)
    bne     a0, s1, 8f
    ld      t0, (X_TLV + 8)(s6)
    ld      t1, (X_TLV + 16)(s6)
    sub     t1, t1, t0
    bne     t1, s7, 8f
    lbu     t2, 0(t0)
    bnez    t2, 8f                          # no unused bits
    addi    t0, t0, 1
    li      t3, QUIC_CERT_P256
    bne     s5, t3, 3f
    lbu     t2, 0(t0)
    li      t3, 4
    bne     t2, t3, 8f
3:  sd      s5, X_KIND(s6)
    sd      t0, X_KEYP(s6)
    li      a0, 1
    j       9f
8:  li      a0, 0
9:  LEAVE   (32 + 64)
END_FUNCTION quic_cert_spki

/*
 * quic_ext_understood(oid, n, understood) writes a u64 flag for the six
 * critical extension OIDs in the local policy (2.5.29.14, 15, 17, 19, 35,
 * 37) and returns status 0. All three buffers start at 8-byte aligned
 * addresses. n points to the independently accessible u64 OID extent.
 */
LOCAL_FUNCTION quic_ext_understood
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    li      t0, 3
    bne     a1, t0, 8f
    lbu     a3, 0(a0)
    li      t0, 0x55
    bne     a3, t0, 8f
    lbu     a3, 1(a0)
    li      t0, 0x1D
    bne     a3, t0, 8f
    lbu     a3, 2(a0)
    li      t0, 0x25
    bltu    t0, a3, 8f
    li      a4, 1
    sll     a4, a4, a3
    li      a5, ((1 << 0x0E) | (1 << 0x0F) | (1 << 0x11) | (1 << 0x13) | (1 << 0x23) | (1 << 0x25))
    and     a4, a4, a5
    snez    a0, a4
    j       9f
8:  li      a0, 0
9:  sd      a0, 0(a2)
    li      a0, 0
    ret
END_FUNCTION quic_ext_understood

/*
 * quic_cert_exts(p, end) -> 1 when the Extensions content at p is a SEQUENCE
 * of Extension elements with one libp2p extension (X_EXT, X_EXT_END) and no
 * other critical extension outside the six-OID policy; else 0.
 * s6 the context. s1 the end of the list, s2 the position, s3 the end of one
 * Extension, s4 critical.
 */
LOCAL_FUNCTION quic_cert_exts
    ENTER   (32 + 80)
    addi    a2, s6, X_TLV
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + 32)
    beqz    a0, 8f
    ld      s2, (X_TLV + 8)(s6)
    ld      s1, (X_TLV + 16)(s6)
1:  bgeu    s2, s1, 5f
    mv      a0, s2
    mv      a1, s1
    addi    a2, s6, X_TLV
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + 32)
    beqz    a0, 8f
    mv      s3, a0
    ld      a0, (X_TLV + 8)(s6)
    mv      a1, s3
    addi    a2, s6, X_TLV2
    li      a3, 0x06
    DER_TAKE_LEGACY (FL + 32)
    beqz    a0, 8f
    mv      s2, a0                          # after the OID
    li      s4, 0
    mv      a0, s2
    mv      a1, s3
    addi    a2, s6, X_TLV
    DER_NEXT_LEGACY (FL + 32)
    beqz    a0, 8f
    ld      t0, X_TLV(s6)
    li      t1, 0x01                        # critical BOOLEAN
    bne     t0, t1, 2f
    ld      t2, (X_TLV + 8)(s6)
    ld      t3, (X_TLV + 16)(s6)
    sub     t4, t3, t2
    li      t1, 1
    bne     t4, t1, 8f
    lbu     s4, 0(t2)
    mv      s2, t3
    mv      a0, s2
    mv      a1, s3
    addi    a2, s6, X_TLV
    DER_NEXT_LEGACY (FL + 32)
    beqz    a0, 8f
    ld      t0, X_TLV(s6)
2:  li      t1, 0x04                        # extnValue
    bne     t0, t1, 8f
    ld      t0, (X_TLV + 16)(s6)
    bne     t0, s3, 8f
    ld      a0, (X_TLV2 + 8)(s6)
    ld      a1, (X_TLV2 + 16)(s6)
    sub     a1, a1, a0
    lla     a2, 414f
    li      a3, 10
    BYTES_IS (FL)
    beqz    a0, 3f
    ld      t0, X_EXT(s6)
    bnez    t0, 8f                          # two libp2p extensions
    ld      t0, (X_TLV + 8)(s6)
    ld      t1, (X_TLV + 16)(s6)
    sd      t0, X_EXT(s6)
    sd      t1, X_EXT_END(s6)
    j       4f
3:  beqz    s4, 4f                          # a critical extension: check the six-OID policy
    ld      a0, (X_TLV2 + 8)(s6)
    ld      a1, (X_TLV2 + 16)(s6)
    bltu    a1, a0, 8f
    sub     a1, a1, a0
    li      t0, 3
    bne     a1, t0, 8f
    # The parsed OID spans three bytes. Stage it at an aligned base.
    lbu     t0, 0(a0)
    lbu     t1, 1(a0)
    lbu     t2, 2(a0)
    sb      t0, (FL + 16)(sp)
    sb      t1, (FL + 17)(sp)
    sb      t2, (FL + 18)(sp)
    sd      a1, FL(sp)
    addi    a0, sp, (FL + 16)
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    quic_ext_understood
    ld      t0, (FL + 8)(sp)
    beqz    t0, 8f
4:  mv      s2, s3
    j       1b
5:  li      a0, 1
    j       9f
8:  li      a0, 0
9:  LEAVE   (32 + 80)
END_FUNCTION quic_cert_exts

/* quic_pb_key(p, n, out): canonical Type then Data, with one-byte varints.
 * The caller supplies the readable span extent in *n.
 * Output stores a type, an offset from p, and a Data length. Leaf.
 */
LOCAL_FUNCTION quic_pb_key
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    li      a6, 4
    bltu    a1, a6, 8f
    lbu     a3, 0(a0)
    li      a7, 0x08
    bne     a3, a7, 8f
    lbu     a4, 1(a0)
    li      a7, 128
    bgeu    a4, a7, 8f
    lbu     a3, 2(a0)
    li      t0, 0x12
    bne     a3, t0, 8f
    lbu     a5, 3(a0)
    bgeu    a5, a7, 8f
    addi    a1, a1, -4
    bne     a1, a5, 8f
    sd      a4, QUIC_PB_KEY_TYPE(a2)
    sd      a6, QUIC_PB_KEY_DATA_OFFSET(a2)
    sd      a5, QUIC_PB_KEY_DATA_LEN(a2)
    li      a0, QUIC_OK
    ret
8:  li      a0, QUIC_INVALID_ARGUMENT
    ret
END_FUNCTION quic_pb_key

/*
 * quic_cert_selfsig() -> 1 when the signature of the certificate verifies
 * with its own key: ECDSA P-256 over the SHA-256 of tbsCertificate, or
 * Ed25519 over tbsCertificate. s5 the work area, s6 the context.
 */
LOCAL_FUNCTION quic_cert_selfsig
    ENTER   (COPY_LOCALS + DER_SIG_WIRE_LOCALS)
    ld      a1, X_TBS(s6)
    ld      a2, X_TBS_END(s6)
    sub     s1, a2, a1
    BYTELIST s5, CW_TBS, (QUIC_BL_FIXED + QUIC_CERT_MAX), s1
    addi    a0, s5, (CW_TBS + QUIC_BL_FIXED)
    mv      a2, s1
    COPY_BYTES 0
    ld      t0, X_KIND(s6)
    li      t1, QUIC_CERT_ED25519
    bne     t0, t1, 1f
    ld      t0, X_SIG_LEN(s6)
    li      t1, 64
    bne     t0, t1, 8f
    li      t2, CW_SIG
    add     a0, s5, t2
    ld      a1, X_SIG(s6)
    li      a2, 64
    COPY_BYTES 0
    li      t2, CW_KEY
    add     a0, s5, t2
    ld      a1, X_KEYP(s6)
    li      a2, 32
    COPY_BYTES 0
    li      t2, CW_KEY
    add     a0, s5, t2
    mv      a1, s5                          # CW_TBS is 0
    li      t2, CW_SIG
    add     a2, s5, t2
    li      t2, CW_VALID
    add     a3, s5, t2
    CALL_GLOBAL crypto_ed25519_verify
    j       2f
1:  ld      a0, X_SIG(s6)
    ld      a1, X_SIG_LEN(s6)
    li      t2, CW_VALID
    add     a2, s5, t2
    li      t2, CW_SIG
    add     a3, s5, t2
    DER_SIG_GET_WIRE 8f, (FL + COPY_LOCALS)
    bnez    a0, 8f
    li      t2, CW_VALID
    add     t2, s5, t2
    ld      t2, 0(t2)
    beqz    t2, 8f
    mv      a0, s5
    li      t2, CW_HASH
    add     a1, s5, t2
    CALL_GLOBAL crypto_sha256
    li      t2, CW_KEY
    add     a0, s5, t2
    ld      a1, X_KEYP(s6)
    li      a2, 65
    COPY_BYTES 0
    li      t2, CW_KEY
    add     a0, s5, t2
    li      t2, CW_HASH
    add     a1, s5, t2
    li      t2, CW_SIG
    add     a2, s5, t2
    li      t2, CW_VALID
    add     a3, s5, t2
    CALL_GLOBAL crypto_p256_verify
2:  bnez    a0, 8f
    li      t2, CW_VALID
    add     t2, s5, t2
    ld      a0, 0(t2)
    j       9f
8:  li      a0, 0
9:  LEAVE   (COPY_LOCALS + DER_SIG_WIRE_LOCALS)
END_FUNCTION quic_cert_selfsig

/*
 * quic_host_verify() -> 1 when the SignedKey of the libp2p extension holds a
 * PublicKey of type Ed25519, Secp256k1 or ECDSA (P-256), and its signature of
 * "libp2p-tls-handshake:" || the SubjectPublicKeyInfo of the certificate
 * verifies with that key: Ed25519 over the message; ECDSA over its SHA-256,
 * in DER, a secp256k1 s above n / 2 taken as n - s. s5 the work area,
 * s6 the context. s1 the SignedKey end, s2 the message length, s3 the SPKI length.
 */
LOCAL_FUNCTION quic_host_verify
    ENTER   ((COPY_LOCALS + 64) + DER_SIG_WIRE_LOCALS)
    ld      a0, X_EXT(s6)
    ld      a1, X_EXT_END(s6)
    addi    a2, s6, X_TLV
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    ld      t0, X_EXT_END(s6)
    bne     a0, t0, 8f
    ld      a0, (X_TLV + 8)(s6)
    ld      s1, (X_TLV + 16)(s6)
    mv      a1, s1
    addi    a2, s6, X_TLV2
    li      a3, 0x04
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    mv      s2, a0
    ld      t0, (X_TLV2 + 8)(s6)
    ld      t1, (X_TLV2 + 16)(s6)
    sub     t1, t1, t0
    sd      t0, X_PROTO(s6)
    sd      t1, X_PROTO_LEN(s6)
    li      t2, QUIC_HOST_MAX
    bltu    t2, t1, 8f
    mv      a0, s2
    mv      a1, s1
    addi    a2, s6, X_TLV2
    li      a3, 0x04
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    bne     a0, s1, 8f
    ld      t0, (X_TLV2 + 8)(s6)
    ld      t1, (X_TLV2 + 16)(s6)
    sub     t1, t1, t0
    sd      t0, X_HSIG(s6)
    sd      t1, X_HSIG_LEN(s6)
    ld      a0, X_PROTO(s6)
    addi    a1, s6, X_PROTO_LEN
    addi    a2, s6, X_HOST_TYPE
    call    quic_pb_key
    bnez    a0, 8f
    ld      t0, X_PROTO(s6)
    ld      t1, X_HOST_DATA(s6)
    add     t0, t0, t1
    sd      t0, X_HOST_DATA(s6)
    /* The message: "libp2p-tls-handshake:" || SubjectPublicKeyInfo. */
    ld      t0, X_SPKI(s6)
    ld      t1, X_SPKI_END(s6)
    sub     s3, t1, t0
    addi    s2, s3, 21
    li      t2, CW_MSG
    add     t3, s5, t2
    BYTELIST t3, 0, 152, s2
    li      t2, (CW_MSG + QUIC_BL_FIXED)
    add     a0, s5, t2
    lla     a1, 415f
    li      a2, 21
    COPY_BYTES 0
    ld      a1, X_SPKI(s6)
    mv      a2, s3
    COPY_BYTES 0
    ld      t0, X_HOST_TYPE(s6)
    li      t1, QUIC_KEY_ED25519
    bne     t0, t1, 1f
    ld      t0, X_HOST_LEN(s6)
    li      t1, 32
    bne     t0, t1, 8f
    ld      t0, X_HSIG_LEN(s6)
    li      t1, 64
    bne     t0, t1, 8f
    li      t2, CW_SIG
    add     a0, s5, t2
    ld      a1, X_HSIG(s6)
    li      a2, 64
    COPY_BYTES 0
    li      t2, CW_KEY
    add     a0, s5, t2
    ld      a1, X_HOST_DATA(s6)
    li      a2, 32
    COPY_BYTES 0
    li      t2, CW_KEY
    add     a0, s5, t2
    li      t2, CW_MSG
    add     a1, s5, t2
    li      t2, CW_SIG
    add     a2, s5, t2
    li      t2, CW_VALID
    add     a3, s5, t2
    CALL_GLOBAL crypto_ed25519_verify
    j       5f
1:  ld      a0, X_HSIG(s6)
    ld      a1, X_HSIG_LEN(s6)
    li      t2, CW_VALID
    add     a2, s5, t2
    li      t2, CW_SIG
    add     a3, s5, t2
    DER_SIG_GET_WIRE 8f, (FL + (COPY_LOCALS + 64))
    bnez    a0, 8f
    li      t2, CW_VALID
    add     t2, s5, t2
    ld      t2, 0(t2)
    beqz    t2, 8f
    li      t2, CW_MSG
    add     a0, s5, t2
    li      t2, CW_HASH
    add     a1, s5, t2
    CALL_GLOBAL crypto_sha256
    ld      t0, X_HOST_TYPE(s6)
    li      t1, QUIC_KEY_SECP256K1
    bne     t0, t1, 2f
    ld      t0, X_HOST_LEN(s6)
    li      t1, 33
    bne     t0, t1, 8f
    li      t2, (CW_SIG + 32)
    add     a0, s5, t2
    call    quic_low_s
    bnez    a0, 8f
    li      t2, CW_KEY
    add     a0, s5, t2
    ld      a1, X_HOST_DATA(s6)
    li      a2, 33
    COPY_BYTES 0
    li      t2, CW_KEY
    add     a0, s5, t2
    li      t2, CW_HASH
    add     a1, s5, t2
    li      t2, CW_SIG
    add     a2, s5, t2
    li      t2, CW_VALID
    add     a3, s5, t2
    CALL_GLOBAL crypto_secp256k1_verify
    j       5f
2:  li      t1, QUIC_KEY_ECDSA
    bne     t0, t1, 8f
    /* An ECDSA host key: a P-256 SubjectPublicKeyInfo, read with the SPKI steps. */
    ld      t0, X_KIND(s6)
    ld      t1, X_KEYP(s6)
    sd      t0, X_SAVE_KIND(s6)
    sd      t1, X_SAVE_KEYP(s6)
    ld      a0, X_HOST_DATA(s6)
    ld      a1, X_HOST_LEN(s6)
    add     a1, a0, a1
    addi    a2, s6, X_TLV2
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    ld      t0, X_HOST_DATA(s6)
    ld      t1, X_HOST_LEN(s6)
    add     t0, t0, t1
    bne     a0, t0, 7f
    ld      a0, (X_TLV2 + 8)(s6)
    ld      a1, (X_TLV2 + 16)(s6)
    call    quic_cert_spki
    beqz    a0, 7f
    ld      t0, X_KIND(s6)
    li      t1, QUIC_CERT_P256
    bne     t0, t1, 7f
    li      t2, CW_KEY
    add     a0, s5, t2
    ld      a1, X_KEYP(s6)
    li      a2, 65
    COPY_BYTES 0
    ld      t0, X_SAVE_KIND(s6)
    ld      t1, X_SAVE_KEYP(s6)
    sd      t0, X_KIND(s6)
    sd      t1, X_KEYP(s6)
    li      t2, CW_KEY
    add     a0, s5, t2
    li      t2, CW_HASH
    add     a1, s5, t2
    li      t2, CW_SIG
    add     a2, s5, t2
    li      t2, CW_VALID
    add     a3, s5, t2
    CALL_GLOBAL crypto_p256_verify
    j       5f
7:  ld      t0, X_SAVE_KIND(s6)
    ld      t1, X_SAVE_KEYP(s6)
    sd      t0, X_KIND(s6)
    sd      t1, X_KEYP(s6)
    j       8f
5:  bnez    a0, 8f
    li      t2, CW_VALID
    add     t2, s5, t2
    ld      a0, 0(t2)
    j       9f
8:  li      a0, 0
9:  LEAVE   ((COPY_LOCALS + 64) + DER_SIG_WIRE_LOCALS)
END_FUNCTION quic_host_verify

/*
 * quic_cert_check(cert, len, now, info, work) -> QUIC_OK when the DER
 * certificate of len bytes meets the libp2p TLS spec at Unix time now, with
 * info filled; else QUIC_INVALID_CERT. work: CW_SIZE bytes at a multiple of 8.
 * s1 the certificate, s2 its end, s3 now, s4 info, s5 work, s6 the context,
 * s7 the position, s8 the tbsCertificate end.
 */
LOCAL_FUNCTION quic_cert_check
    ENTER   (COPY_LOCALS + 64)
    mv      s1, a0
    add     s2, a0, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    li      t0, CW_CTX
    add     s6, s5, t0
    li      t0, QUIC_CERT_MAX
    bltu    t0, a1, 8f
    mv      a0, s6
    li      a1, X_SIZE
    ZERO_BYTES 0
    /* Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue } */
    mv      a0, s1
    mv      a1, s2
    addi    a2, s6, X_TLV
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    bne     a0, s2, 8f
    ld      s7, (X_TLV + 8)(s6)             # position
    sd      s7, X_TBS(s6)
    mv      a0, s7
    mv      a1, s2
    addi    a2, s6, X_TLV2
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    sd      a0, X_TBS_END(s6)
    ld      t0, (X_TLV2 + 8)(s6)            # the tbsCertificate content
    ld      t1, (X_TLV2 + 16)(s6)
    sd      t0, X_POS(s6)
    sd      t1, X_END(s6)
    mv      s7, a0
    mv      a1, s2
    addi    a2, s6, X_TLV
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    mv      s7, a0
    /* Stage the bounded DER contents in an aligned caller-owned extent. */
    ld      t0, (X_TLV + 8)(s6)
    ld      t1, (X_TLV + 16)(s6)
    sub     t1, t1, t0
    li      t2, 10
    beq     t1, t2, 6f
    li      t2, 5
    bne     t1, t2, 8f
6:  addi    a0, s6, X_TLV2
    sd      t1, 16(a0)
    mv      a1, a0
    add     t1, t1, t0
7:  lbu     t2, 0(t0)
    sb      t2, 0(a1)
    addi    t0, t0, 1
    addi    a1, a1, 1
    bne     t0, t1, 7b
    addi    a1, a0, 16
    addi    a2, s6, X_SIGALG
    call    quic_cert_alg
    bnez    a0, 8f
    ld      t0, X_SIGALG(s6)
    beqz    t0, 8f
    mv      a0, s7
    mv      a1, s2
    addi    a2, s6, X_TLV
    li      a3, 0x03
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    bne     a0, s2, 8f
    ld      t0, (X_TLV + 8)(s6)
    ld      t1, (X_TLV + 16)(s6)
    bgeu    t0, t1, 8f
    lbu     t2, 0(t0)
    bnez    t2, 8f
    addi    t0, t0, 1
    sub     t1, t1, t0
    sd      t0, X_SIG(s6)
    sd      t1, X_SIG_LEN(s6)
    /* tbsCertificate */
    ld      s7, X_POS(s6)
    ld      s8, X_END(s6)
    mv      a0, s7
    mv      a1, s8
    addi    a2, s6, X_TLV
    DER_NEXT_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    ld      t0, X_TLV(s6)
    li      t1, 0xA0                        # version, optional
    bne     t0, t1, 1f
    ld      s7, (X_TLV + 16)(s6)
1:  mv      a0, s7                          # serialNumber
    mv      a1, s8
    addi    a2, s6, X_TLV
    li      a3, 0x02
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    mv      a1, s8                          # signature
    addi    a2, s6, X_TLV
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    mv      a1, s8                          # issuer
    addi    a2, s6, X_TLV
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    mv      a1, s8                          # validity
    addi    a2, s6, X_TLV2
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    mv      s7, a0
    ld      a0, (X_TLV2 + 8)(s6)
    ld      a1, (X_TLV2 + 16)(s6)
    addi    a2, s6, X_TLV
    DER_NEXT_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    ld      a0, X_TLV(s6)
    ld      a1, (X_TLV + 8)(s6)
    ld      a2, (X_TLV + 16)(s6)
    sub     a2, a2, a1
    call    quic_der_time
    li      t0, -1
    beq     a0, t0, 8f
    blt     s3, a0, 8f                      # not before
    ld      a0, (X_TLV + 16)(s6)
    ld      a1, (X_TLV2 + 16)(s6)
    addi    a2, s6, X_TLV
    DER_NEXT_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    ld      t0, (X_TLV + 16)(s6)
    ld      t1, (X_TLV2 + 16)(s6)
    bne     t0, t1, 8f
    ld      a0, X_TLV(s6)
    ld      a1, (X_TLV + 8)(s6)
    ld      a2, (X_TLV + 16)(s6)
    sub     a2, a2, a1
    call    quic_der_time
    li      t0, -1
    beq     a0, t0, 8f
    blt     a0, s3, 8f                      # not after
    mv      a0, s7                          # subject
    mv      a1, s8
    addi    a2, s6, X_TLV
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    mv      s7, a0
    sd      s7, X_SPKI(s6)                  # subjectPublicKeyInfo
    mv      a1, s8
    addi    a2, s6, X_TLV2
    li      a3, 0x30
    DER_TAKE_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    sd      a0, X_SPKI_END(s6)
    mv      s7, a0
    ld      a0, (X_TLV2 + 8)(s6)
    ld      a1, (X_TLV2 + 16)(s6)
    call    quic_cert_spki
    beqz    a0, 8f
2:  bgeu    s7, s8, 3f                      # issuerUniqueID, subjectUniqueID, extensions
    mv      a0, s7
    mv      a1, s8
    addi    a2, s6, X_TLV2
    DER_NEXT_LEGACY (FL + COPY_LOCALS)
    beqz    a0, 8f
    ld      t0, X_TLV2(s6)
    li      t1, 0xA3
    bne     t0, t1, 8f
    ld      t0, X_EXT(s6)
    bnez    t0, 8f
    ld      a0, (X_TLV2 + 8)(s6)
    ld      a1, (X_TLV2 + 16)(s6)
    mv      s7, a1                          # after the extensions
    call    quic_cert_exts
    beqz    a0, 8f
    ld      t0, X_EXT(s6)
    beqz    t0, 8f
    j       2b
3:  ld      t0, X_EXT(s6)
    beqz    t0, 8f
    ld      t0, X_KIND(s6)
    ld      t1, X_SIGALG(s6)
    bne     t0, t1, 8f
    call    quic_cert_selfsig
    beqz    a0, 8f
    call    quic_host_verify
    beqz    a0, 8f
    /* CertInfo */
    addi    a0, s4, 8
    li      a1, (QUIC_CI_FIXED - 8)
    ZERO_BYTES 0
    ld      t0, X_KIND(s6)
    sd      t0, QUIC_CI_KIND(s4)
    addi    a0, s4, QUIC_CI_KEY
    ld      a1, X_KEYP(s6)
    li      a2, 32
    li      t1, QUIC_CERT_P256
    bne     t0, t1, 4f
    li      a2, 65
4:  COPY_BYTES 0
    ld      a2, X_PROTO_LEN(s6)
    sd      a2, QUIC_CI_HOST_LEN(s4)
    addi    a0, s4, QUIC_CI_HOST
    ld      a1, X_PROTO(s6)
    COPY_BYTES 0
    li      a0, QUIC_OK
    j       9f
8:  li      a0, QUIC_INVALID_CERT
9:  LEAVE   (COPY_LOCALS + 64)
END_FUNCTION quic_cert_check

/*
 * quic_cert_verify(cert, now, scratch, info) -> status: quic_cert_check of a
 * ByteList certificate at the Unix time at now. The scratch: its size,
 * then the work area.
 */
FUNCTION quic_cert_verify
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    ld      t0, 0(s3)
    li      t1, QUIC_CERT_SCRATCH
    li      a0, QUIC_BUFFER_TOO_SMALL
    bltu    t0, t1, 9f
    ld      t0, 0(s4)
    li      t1, QUIC_CI_FIXED
    bltu    t0, t1, 9f
    ld      a0, QUIC_BL_OFFSET(s1)
    add     a0, s1, a0
    ld      a1, QUIC_BL_COUNT(s1)
    ld      a2, 0(s2)
    mv      a3, s4
    addi    a4, s3, 8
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
    ld      a5, QUIC_DER_WRAP_SRC_OFFSET(a1)
    add     a0, a0, a5
    ld      a5, QUIC_DER_WRAP_DST_OFFSET(a1)
    add     a2, a2, a5
    ld      a4, QUIC_DER_WRAP_COUNT(a1)
    lbu     a5, QUIC_DER_WRAP_TAG(a1)
    mv      a6, a2
    sb      a5, 0(a2)
    addi    a2, a2, 1
    li      a7, 128
    bltu    a4, a7, 1f
    li      a7, 256
    bltu    a4, a7, 2f
    li      a5, 0x82
    sb      a5, 0(a2)
    srli    a5, a4, 8
    sb      a5, 1(a2)
    addi    a2, a2, 2
    j       1f
2:  li      a5, 0x81
    sb      a5, 0(a2)
    addi    a2, a2, 1
1:  sb      a4, 0(a2)
    addi    a2, a2, 1
    sub     a6, a2, a6
    add     a6, a6, a4
    sd      a6, 0(a3)
    beqz    a4, 4f
3:  lbu     a5, 0(a0)
    sb      a5, 0(a2)
    addi    a0, a0, 1
    addi    a2, a2, 1
    addi    a4, a4, -1
    bnez    a4, 3b
4:  li      a0, 0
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
 * s1 area A, s2 area B, s3 length, s4 the key type, s5 the serial.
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
    sb      a1, (FL + CB_WRAP + QUIC_DER_WRAP_TAG)(sp)
    sd      a3, (FL + CB_WRAP + QUIC_DER_WRAP_COUNT)(sp)
    andi    a5, a2, 7
    sd      a5, (FL + CB_WRAP + QUIC_DER_WRAP_SRC_OFFSET)(sp)
    sd      a0, (FL + CB_WRAP_CURSOR)(sp)
    andi    a5, a0, 7
    sd      a5, (FL + CB_WRAP + QUIC_DER_WRAP_DST_OFFSET)(sp)
    andi    a5, a0, -8
    andi    a0, a2, -8
    mv      a2, a5
    addi    a1, sp, (FL + CB_WRAP)
    addi    a3, sp, (FL + CB_WRAP_WRITTEN)
    call    quic_der_wrap
    ld      a0, (FL + CB_WRAP_WRITTEN)(sp)
    ld      a5, (FL + CB_WRAP_CURSOR)(sp)
    add     a0, a0, a5
.endm

LOCAL_FUNCTION quic_cert_build
    ENTER   COPY_LOCALS, CB_FRAME
    addi    s1, sp, (FL + CB_A)
    addi    s2, sp, (FL + CB_B)
    ld      s4, (ST_CONFIG + QUIC_CFG_KEY_TYPE)(s9)
    li      t0, ST_CERT_PRIV
    add     a0, s9, t0
    addi    a1, sp, (FL + CB_PUB)
    CALL_GLOBAL crypto_p256_public_key
    /* The message the host key signs: the prefix, then the SPKI. */
    li      t0, 112
    addi    t1, sp, (FL + CB_MSG)
    BYTELIST t1, 0, 136, t0
    addi    a0, sp, (FL + CB_MSG + QUIC_BL_FIXED)
    lla     a1, 415f
    li      a2, 21
    COPY_BYTES 0, CB_FRAME
    lla     a1, 417f
    li      a2, 26
    COPY_BYTES 0, CB_FRAME
    addi    a1, sp, (FL + CB_PUB)
    li      a2, 65
    COPY_BYTES 0, CB_FRAME
    li      t0, QUIC_KEY_ED25519
    bne     s4, t0, 1f
    addi    a0, s9, (ST_CONFIG + QUIC_CFG_KEY)
    addi    a1, sp, (FL + CB_MSG)
    addi    a2, sp, (FL + CB_SIG)
    CALL_GLOBAL crypto_ed25519_sign
    addi    a0, sp, (FL + CB_DER)
    addi    a1, sp, (FL + CB_SIG)
    li      a2, 64
    COPY_BYTES 0, CB_FRAME
    li      s3, 64
    j       2f
1:  addi    a0, sp, (FL + CB_MSG)
    addi    a1, sp, (FL + CB_HASH)
    CALL_GLOBAL crypto_sha256
    addi    a0, s9, (ST_CONFIG + QUIC_CFG_KEY)
    addi    a1, sp, (FL + CB_HASH)
    addi    a2, sp, (FL + CB_SIG)
    CALL_GLOBAL crypto_secp256k1_sign
    addi    a0, sp, (FL + CB_SIG)
    addi    a1, sp, (FL + CB_DER)
    addi    a2, sp, (FL + CB_HASH)
    call    quic_der_sig_put
    ld      s3, (FL + CB_HASH)(sp)
2:  /* SignedKey ::= SEQUENCE { publicKey OCTET STRING, signature OCTET STRING } */
    mv      a0, s1
    li      a1, 0x04
    li      t0, ST_HOST_PROTO
    add     a2, s9, t0
    ld      a3, ST_HOST_PROTO_LEN(s9)
    CERT_DER_APPEND
    li      a1, 0x04
    addi    a2, sp, (FL + CB_DER)
    mv      a3, s3
    CERT_DER_APPEND
    sub     a3, a0, s1
    mv      a0, s2
    li      a1, 0x30
    mv      a2, s1
    CERT_DER_APPEND                   # B: SignedKey
    sub     s3, a0, s2
    /* Extension ::= SEQUENCE { extnID, extnValue OCTET STRING } */
    mv      a0, s1
    li      a1, 0x06
    lla     a2, 414f
    li      a3, 10
    CERT_DER_APPEND
    li      a1, 0x04
    mv      a2, s2
    mv      a3, s3
    CERT_DER_APPEND
    sub     a3, a0, s1
    mv      a0, s2
    li      a1, 0x30
    mv      a2, s1
    CERT_DER_APPEND                   # B: Extension
    sub     a3, a0, s2
    mv      a0, s1
    li      a1, 0x30
    mv      a2, s2
    CERT_DER_APPEND                   # A: Extensions
    sub     a3, a0, s1
    mv      a0, s2
    li      a1, 0xA3
    mv      a2, s1
    CERT_DER_APPEND                   # B: [3] Extensions
    sub     s3, a0, s2
    /* tbsCertificate: the template, the serial, the key, then [3]. */
    mv      a0, s1
    lla     a1, 416f
    li      a2, 5
    COPY_BYTES 0, CB_FRAME
    li      t0, 0x02
    sb      t0, 0(a0)
    li      t0, 8
    sb      t0, 1(a0)
    addi    s5, a0, 2
    mv      a0, s5
    li      a1, 8
    call    quic_random
    lbu     t0, 0(s5)
    andi    t0, t0, 0x3F
    ori     t0, t0, 0x40                    # a positive INTEGER with no leading zero
    sb      t0, 0(s5)
    addi    a0, s5, 8
    lla     a1, 418f
    li      a2, (12 + 34 + 34 + 34)
    COPY_BYTES 0, CB_FRAME
    lla     a1, 417f
    li      a2, 26
    COPY_BYTES 0, CB_FRAME
    addi    a1, sp, (FL + CB_PUB)
    li      a2, 65
    COPY_BYTES 0, CB_FRAME
    mv      a1, s2
    mv      a2, s3
    COPY_BYTES 0, CB_FRAME
    sub     a3, a0, s1
    mv      a0, s2
    li      a1, 0x30
    mv      a2, s1
    CERT_DER_APPEND                   # B: tbsCertificate
    sub     s3, a0, s2
    /* signatureValue: ECDSA P-256 over the SHA-256 of tbsCertificate. */
    addi    t0, s2, -QUIC_BL_FIXED          # a ByteList header before B: in A, unused now
    li      t1, (512 + QUIC_BL_FIXED)
    sd      t1, QUIC_BL_SIZE(t0)
    li      t1, QUIC_BL_FIXED
    sd      t1, QUIC_BL_OFFSET(t0)
    sd      s3, QUIC_BL_COUNT(t0)
    mv      a0, t0
    addi    a1, sp, (FL + CB_HASH)
    CALL_GLOBAL crypto_sha256
    li      t0, ST_CERT_PRIV
    add     a0, s9, t0
    addi    a1, sp, (FL + CB_HASH)
    addi    a2, sp, (FL + CB_SIG)
    CALL_GLOBAL crypto_p256_sign
    sb      zero, (FL + CB_DER + 7)(sp)
    addi    a0, sp, (FL + CB_SIG)
    addi    a1, sp, (FL + CB_DER + 8)
    addi    a2, sp, (FL + CB_HASH)
    call    quic_der_sig_put
    ld      a0, (FL + CB_HASH)(sp)
    addi    s4, a0, 1                       # the BIT STRING content
    /* Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue } */
    mv      a0, s1
    mv      a1, s2
    mv      a2, s3
    COPY_BYTES 0, CB_FRAME
    lla     a1, 418f
    li      a2, 12
    COPY_BYTES 0, CB_FRAME
    li      a1, 0x03
    addi    a2, sp, (FL + CB_DER + 7)
    mv      a3, s4
    CERT_DER_APPEND
    sub     a3, a0, s1
    li      t0, ST_CERT
    add     a0, s9, t0
    li      a1, 0x30
    mv      a2, s1
    CERT_DER_APPEND
    li      t0, ST_CERT
    add     t0, s9, t0
    sub     t0, a0, t0
    sd      t0, ST_CERT_LEN(s9)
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
/* n / 2 and n of secp256k1, big endian. */
420:
    .byte   0x7F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
    .byte   0x5D, 0x57, 0x6E, 0x73, 0x57, 0xA4, 0x50, 0x1D, 0xDF, 0xE9, 0x2F, 0x46, 0x68, 0x1B, 0x20, 0xA0
421:
    .byte   0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE
    .byte   0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41
    .p2align 2

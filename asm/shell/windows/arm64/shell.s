/*
 * asm-quic shell for Windows on ARM64: UDP sockets, the clock and random
 * bytes, through Winsock 2, kernel32 and bcrypt.
 * Requirements: docs/reference/shell.md. Layouts: include/quic.inc.
 *
 * The functions use AAPCS64 and call the Windows APIs with the same
 * convention; a call may change x0 to x17. x18 is never used. Each socket
 * holds one WSAStartup, which its close ends with WSACleanup. The steps
 * follow the Linux ARM64 shell.
 */
.set ISA_ARM64, 1
.include "quic.inc"
.include "platform.inc"

/* Windows numbers: the llvm-mingw headers. */
.set OS_AF_INET, 2                      /* winsock2.h */
.set OS_AF_INET6, 23                    /* winsock2.h */
.set OS_SOCK_DGRAM, 2                   /* winsock2.h */
.set OS_IPPROTO_UDP, 17                 /* winsock2.h */
.set OS_SOL_SOCKET, 0xFFFF              /* winsock2.h */
.set OS_SO_SNDBUF, 0x1001               /* winsock2.h */
.set OS_SO_RCVBUF, 0x1002               /* winsock2.h */
.set OS_IPPROTO_IPV6, 41                /* winsock2.h */
.set OS_IPV6_V6ONLY, 27                 /* ws2ipdef.h */
.set OS_POLLIN, 0x0100                  /* POLLRDNORM, winsock2.h */
.set OS_FIONBIO, 0x8004667E             /* winsock2.h */
.set OS_SIO_UDP_CONNRESET, 0x9800000C   /* _WSAIOW(IOC_VENDOR, 12), mstcpip.h */
.set OS_RNG_FLAGS, 2                    /* bcrypt.h: BCRYPT_USE_SYSTEM_PREFERRED_RNG */
.set OS_WINSOCK_VERSION, 0x0202
.set OS_WSADATA_SIZE, 416               /* sizeof(WSADATA) on 64-bit Windows: 408 */
.set SOCKET_BUFFER, 4194304             /* bytes asked for each socket buffer */

/* reg = a constant of up to 32 bits. */
.macro MOV32 reg, v
    movz    \reg, #((\v) & 0xFFFF)
    movk    \reg, #(((\v) >> 16) & 0xFFFF), lsl #16
.endm

/* The frame of a shell function: x29, x30, x19-x28, then locals at sp + 96. */
.macro SENTER locals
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
    stp     x25, x26, [sp, #64]
    UNWIND_SAVE_REGP x25, x26, 64, (96 + \locals)
    stp     x27, x28, [sp, #80]
    UNWIND_SAVE_REGP x27, x28, 80, (96 + \locals)
    UNWIND_END_PROLOGUE
.endm

.macro SLEAVE locals
    UNWIND_BEGIN_EPILOGUE
    ldp     x27, x28, [sp, #80]
    UNWIND_RESTORE_REGP x27, x28, 80
    ldp     x25, x26, [sp, #64]
    UNWIND_RESTORE_REGP x25, x26, 64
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

/* ---------------------------------------------------------------- Winsock */

/*
 * quic_shell_wsa_start() -> the WSAStartup result: 0 when Winsock 2.2
 * started. The WSADATA lies at sp, below the frame record.
 */
LOCAL_FUNCTION quic_shell_wsa_start
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    sub     sp, sp, #OS_WSADATA_SIZE
    UNWIND_ALLOC OS_WSADATA_SIZE
    UNWIND_END_PROLOGUE
    mov     w0, #OS_WINSOCK_VERSION
    mov     x1, sp
    CALL_GLOBAL WSAStartup
    mov     w0, w0
    UNWIND_BEGIN_EPILOGUE
    add     sp, sp, #OS_WSADATA_SIZE
    UNWIND_FREE OS_WSADATA_SIZE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_shell_wsa_start

/*
 * quic_shell_no_connreset(socket, result) -> status: WSAIoctl SIO_UDP_CONNRESET FALSE, so an
 * ICMP port unreachable gives no WSAECONNRESET on reads. The ninth argument
 * lies at sp, below the frame record; the input at sp + 16, the bytes
 * returned at sp + 20.
 */
LOCAL_FUNCTION quic_shell_no_connreset
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    sub     sp, sp, #32
    UNWIND_ALLOC 32
    UNWIND_END_PROLOGUE
    ldr     x0, [x0]
    str     x1, [sp, #8]                    /* result beyond the ninth argument */
    str     xzr, [sp]                       /* no completion routine */
    str     wzr, [sp, #16]                  /* FALSE */
    MOV32   w1, OS_SIO_UDP_CONNRESET
    add     x2, sp, #16
    mov     w3, #4
    mov     x4, #0
    mov     w5, #0
    add     x6, sp, #20
    mov     x7, #0
    CALL_GLOBAL WSAIoctl
    ldr     x9, [sp, #8]
    mov     w0, w0
    str     x0, [x9]
    mov     x0, #QUIC_OK
    UNWIND_BEGIN_EPILOGUE
    add     sp, sp, #32
    UNWIND_FREE 32
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_shell_no_connreset

/* ---------------------------------------------------------------- Addresses */

/*
 * quic_shell_sockaddr(addr, dst, length) -> status
 * of an Address: sockaddr_in (16 bytes) or sockaddr_in6 (28 bytes). A leaf.
 */
LOCAL_FUNCTION quic_shell_sockaddr
    UNWIND_END_PROLOGUE
    stp     xzr, xzr, [x1]
    stp     xzr, xzr, [x1, #16]
    ldr     x6, [x0, #QUIC_ADDR_PORT]
    rev16   w6, w6
    strh    w6, [x1, #2]
    ldr     x3, [x0, #QUIC_ADDR_FAMILY]
    cmp     x3, #6
    b.eq    1f
    mov     w4, #OS_AF_INET
    strh    w4, [x1]
    ldr     w4, [x0, #QUIC_ADDR_IP]
    str     w4, [x1, #4]
    mov     x4, #16
    str     x4, [x2]
    mov     x0, xzr
    ret
1:  mov     w4, #OS_AF_INET6
    strh    w4, [x1]
    ldr     x4, [x0, #QUIC_ADDR_IP]
    ldr     x5, [x0, #(QUIC_ADDR_IP + 8)]
    str     x4, [x1, #8]
    str     x5, [x1, #16]
    mov     x4, #28
    str     x4, [x2]
    mov     x0, xzr
    ret
END_FUNCTION quic_shell_sockaddr

/* quic_shell_address(sockaddr, dst) -> status: the Address of a native socket address. A leaf. */
LOCAL_FUNCTION quic_shell_address
    UNWIND_END_PROLOGUE
    stp     xzr, xzr, [x1, #16]
    ldrh    w2, [x0, #2]
    rev16   w2, w2
    str     x2, [x1, #QUIC_ADDR_PORT]
    ldrh    w3, [x0]
    cmp     w3, #OS_AF_INET6
    b.eq    1f
    mov     x3, #4
    str     x3, [x1, #QUIC_ADDR_FAMILY]
    ldr     w4, [x0, #4]
    str     w4, [x1, #QUIC_ADDR_IP]
    mov     x0, xzr
    ret
1:  mov     x3, #6
    str     x3, [x1, #QUIC_ADDR_FAMILY]
    ldr     x4, [x0, #8]
    ldr     x5, [x0, #16]
    stp     x4, x5, [x1, #QUIC_ADDR_IP]
    mov     x0, xzr
    ret
END_FUNCTION quic_shell_address

/* ---------------------------------------------------------------- Time */

/* quic_shell_now(output) -> status. Preserve output across both calls.
 * Split the counter at whole seconds before scaling the remainder. */
LOCAL_FUNCTION quic_shell_now
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    sub     sp, sp, #32
    UNWIND_ALLOC 32
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    mov     x0, sp
    CALL_GLOBAL QueryPerformanceCounter
    add     x0, sp, #8
    CALL_GLOBAL QueryPerformanceFrequency
    ldr     x9, [sp]
    ldr     x10, [sp, #8]
    udiv    x11, x9, x10
    msub    x12, x11, x10, x9
    MOV32   x13, 1000000
    mul     x11, x11, x13
    mul     x12, x12, x13
    udiv    x12, x12, x10
    add     x11, x11, x12
    ldr     x9, [sp, #16]
    str     x11, [x9]
    mov     x0, #QUIC_OK
    UNWIND_BEGIN_EPILOGUE
    add     sp, sp, #32
    UNWIND_FREE 32
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION quic_shell_now

/* ---------------------------------------------------------------- Functions */

/* quic_shell_init(ctx) -> status: a context with no socket. */
.p2align 5                              /* keep the public shell block 32-byte aligned */
FUNCTION quic_shell_init
    SENTER  0
    ldr     x9, [x0, #QUIC_SH_SIZE]
    mov     x10, #QUIC_SHELL_SIZE
    cmp     x9, x10
    mov     x1, x0
    mov     x0, #QUIC_BUFFER_TOO_SMALL
    b.lo    9f
    str     xzr, [x1, #QUIC_SH_COUNT]
    mov     x0, #QUIC_OK
9:  SLEAVE  0
END_FUNCTION quic_shell_init

/*
 * quic_shell_bind(ctx, addr, result) -> status: a non-blocking UDP socket bound
 * to the address (port 0 picks one), IPv6 only for an IPv6 address, with big
 * buffers and best-effort suppression of WSAECONNRESET. On OS failure
 * return QUIC_OK with QUIC_NONE and cleanup results.
 * x19 ctx, x20 addr, x21 result, x22 the socket, x23 the entry.
 */
.set SB_SA, 0                           /* 32 bytes */
.set SB_LEN, 32
.set SB_OPT, 40
.set SB_FRAME, 48
FUNCTION quic_shell_bind
    SENTER  SB_FRAME
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    ldr     x9, [x19, #QUIC_SH_COUNT]
    mov     x0, #QUIC_BUFFER_TOO_SMALL
    cmp     x9, #QUIC_SH_MAX
    b.hs    9f
    mov     x9, #QUIC_NONE
    str     x9, [x21, #QUIC_BR_SOCKET]
    str     x9, [x21, #QUIC_BR_HANDLE]
    str     xzr, [x21, #QUIC_BR_CLOSE]
    str     xzr, [x21, #QUIC_BR_CLEANUP]
    str     xzr, [x21, #QUIC_BR_STARTED]
    bl      quic_shell_wsa_start
    cbnz    w0, 8f
    mov     x9, #1
    str     x9, [x21, #QUIC_BR_STARTED]
    ldr     x9, [x20, #QUIC_ADDR_FAMILY]
    mov     w0, #OS_AF_INET
    cmp     x9, #6
    mov     w10, #OS_AF_INET6
    csel    w0, w10, w0, eq
    mov     w1, #OS_SOCK_DGRAM
    mov     w2, #OS_IPPROTO_UDP
    CALL_GLOBAL socket
    cmn     x0, #1                          /* INVALID_SOCKET */
    b.eq    6f
    mov     x22, x0
    mov     w9, #1
    str     w9, [sp, #(96 + SB_OPT)]
    MOV32   w1, OS_FIONBIO
    add     x2, sp, #(96 + SB_OPT)
    CALL_GLOBAL ioctlsocket
    cbnz    w0, 7f
    str     x22, [sp, #(96 + SB_SA)]
    add     x0, sp, #(96 + SB_SA)
    add     x1, x0, #8
    bl      quic_shell_no_connreset         /* reads still work without it: not an error */
    ldr     x9, [x20, #QUIC_ADDR_FAMILY]
    cmp     x9, #6
    b.ne    1f
    mov     w9, #1
    str     w9, [sp, #(96 + SB_OPT)]
    mov     x0, x22
    mov     w1, #OS_IPPROTO_IPV6
    mov     w2, #OS_IPV6_V6ONLY
    add     x3, sp, #(96 + SB_OPT)
    mov     w4, #4
    CALL_GLOBAL setsockopt
    cbnz    w0, 7f
1:  MOV32   w9, SOCKET_BUFFER
    str     w9, [sp, #(96 + SB_OPT)]
    mov     x0, x22
    mov     w1, #OS_SOL_SOCKET
    mov     w2, #OS_SO_RCVBUF
    add     x3, sp, #(96 + SB_OPT)
    mov     w4, #4
    CALL_GLOBAL setsockopt                  /* the OS may refuse the size: not an error */
    mov     x0, x22
    mov     w1, #OS_SOL_SOCKET
    mov     w2, #OS_SO_SNDBUF
    add     x3, sp, #(96 + SB_OPT)
    mov     w4, #4
    CALL_GLOBAL setsockopt
    mov     x0, x20
    add     x1, sp, #(96 + SB_SA)
    add     x2, sp, #(96 + SB_LEN)
    bl      quic_shell_sockaddr
    ldr     x2, [sp, #(96 + SB_LEN)]
    mov     x0, x22
    add     x1, sp, #(96 + SB_SA)
    CALL_GLOBAL bind
    cbnz    w0, 7f
    mov     w9, #32
    str     w9, [sp, #(96 + SB_LEN)]
    mov     x0, x22
    add     x1, sp, #(96 + SB_SA)
    add     x2, sp, #(96 + SB_LEN)
    CALL_GLOBAL getsockname
    cbnz    w0, 7f
    ldr     x9, [x19, #QUIC_SH_COUNT]
    mov     x10, #QUIC_SH_STRIDE
    madd    x23, x9, x10, x19
    add     x23, x23, #QUIC_SH_SOCKETS
    str     x22, [x23, #QUIC_SH_FD]
    add     x1, x23, #QUIC_SH_LOCAL
    add     x0, sp, #(96 + SB_SA)
    bl      quic_shell_address
    ldr     x9, [x19, #QUIC_SH_COUNT]
    str     x9, [x21, #QUIC_BR_SOCKET]
    add     x9, x9, #1
    str     x9, [x19, #QUIC_SH_COUNT]
    add     x1, x21, #QUIC_BR_LOCAL
    add     x0, sp, #(96 + SB_SA)
    bl      quic_shell_address
    mov     x0, #QUIC_OK
    b       9f
7:  str     x22, [x21, #QUIC_BR_HANDLE]
    mov     x0, x22
    CALL_GLOBAL closesocket
    str     w0, [x21, #QUIC_BR_CLOSE]
6:  CALL_GLOBAL WSACleanup
    str     w0, [x21, #QUIC_BR_CLEANUP]
8:  mov     x0, #QUIC_OK
9:  SLEAVE  SB_FRAME
END_FUNCTION quic_shell_bind

/*
 * quic_shell_send(ctx, actions) -> status: each SEND action of the list goes
 * out with sendto; a datagram the OS does not take is lost, as UDP allows.
 * x19 ctx, x20 position, x21 end, x22 the action, x24 the socket.
 */
.set SS_SA, 0
.set SS_LEN, 32
.set SS_FRAME, 48
FUNCTION quic_shell_send
    SENTER  SS_FRAME
    mov     x19, x0
    ldr     x9, [x1, #QUIC_BL_OFFSET]
    add     x20, x1, x9
    ldr     x10, [x1, #QUIC_BL_COUNT]
    add     x21, x20, x10
1:  cmp     x20, x21
    b.hs    8f
    mov     x22, x20
    ldr     x9, [x22, #QUIC_ACT_SIZE]
    add     x20, x20, x9
    ldr     x9, [x22, #QUIC_ACT_KIND]
    cmp     x9, #QUIC_ACTION_SEND
    b.ne    1b
    ldr     x9, [x22, #QUIC_ACT_SOCKET]
    ldr     x10, [x19, #QUIC_SH_COUNT]
    cmp     x9, x10
    b.hs    1b
    mov     x10, #QUIC_SH_STRIDE
    madd    x23, x9, x10, x19
    ldr     x24, [x23, #(QUIC_SH_SOCKETS + QUIC_SH_FD)]
    add     x0, x22, #QUIC_ACT_ADDR
    add     x1, sp, #(96 + SS_SA)
    add     x2, sp, #(96 + SS_LEN)
    bl      quic_shell_sockaddr
    ldr     x5, [sp, #(96 + SS_LEN)]
    mov     x0, x24
    add     x1, x22, #QUIC_ACT_DATA
    ldr     x2, [x22, #QUIC_ACT_COUNT]
    mov     w3, #0
    add     x4, sp, #(96 + SS_SA)
    CALL_GLOBAL sendto
    b       1b
8:  mov     x0, #QUIC_OK
    SLEAVE  SS_FRAME
END_FUNCTION quic_shell_send

/*
 * quic_shell_receive(ctx, events) -> status: DATAGRAM events for the
 * datagrams waiting on each socket, while the list has room for one of
 * QUIC_RECEIVE_MAX bytes.
 * x19 ctx, x20 events, x21 socket index, x22 the socket, x23 the event.
 */
.set SR_SA, 0
.set SR_LEN, 32
.set SR_FRAME, 48
FUNCTION quic_shell_receive
    SENTER  SR_FRAME
    mov     x19, x0
    mov     x20, x1
    mov     x21, #0
1:  ldr     x9, [x19, #QUIC_SH_COUNT]
    cmp     x21, x9
    b.hs    8f
    mov     x10, #QUIC_SH_STRIDE
    madd    x9, x21, x10, x19
    ldr     x22, [x9, #(QUIC_SH_SOCKETS + QUIC_SH_FD)]
2:  ldr     x9, [x20, #QUIC_BL_SIZE]        /* room for one more */
    ldr     x10, [x20, #QUIC_BL_COUNT]
    ldr     x11, [x20, #QUIC_BL_OFFSET]
    sub     x9, x9, x11
    sub     x9, x9, x10
    cmp     x9, #(QUIC_EV_DATA + QUIC_RECEIVE_MAX)
    b.lo    8f
    add     x23, x20, x11
    add     x23, x23, x10
    mov     w9, #32
    str     w9, [sp, #(96 + SR_LEN)]
    mov     x0, x22
    add     x1, x23, #QUIC_EV_DATA
    mov     w2, #QUIC_RECEIVE_MAX
    mov     w3, #0
    add     x4, sp, #(96 + SR_SA)
    add     x5, sp, #(96 + SR_LEN)
    CALL_GLOBAL recvfrom
    cmn     w0, #1                          /* SOCKET_ERROR */
    b.eq    3f
    mov     w0, w0
    str     x0, [x23, #QUIC_EV_COUNT]
    add     x9, x0, #(QUIC_EV_DATA + 7)
    and     x9, x9, #~7
    str     x9, [x23, #QUIC_EV_SIZE]
    mov     x10, #QUIC_EVENT_DATAGRAM
    str     x10, [x23, #QUIC_EV_KIND]
    str     x21, [x23, #QUIC_EV_SOCKET]
    ldr     x10, [x20, #QUIC_BL_COUNT]
    add     x10, x10, x9
    str     x10, [x20, #QUIC_BL_COUNT]
    add     x1, x23, #QUIC_EV_ADDR
    add     x0, sp, #(96 + SR_SA)
    bl      quic_shell_address
    b       2b
3:  add     x21, x21, #1                    /* WSAEWOULDBLOCK or an error: the next socket */
    b       1b
8:  mov     x0, #QUIC_OK
    SLEAVE  SR_FRAME
END_FUNCTION quic_shell_receive

/*
 * quic_shell_wait(ctx, until) -> status: waits with WSAPoll until a socket
 * can be read or the monotonic time in microseconds at until, at most 60 s;
 * WSAPoll counts whole milliseconds, so the wait rounds up. With no socket,
 * or when WSAPoll fails, it sleeps instead.
 * x19 ctx, x20 until, x21 the socket count, x22 index, x23 milliseconds.
 */
.set SW_FDS, 0                          /* QUIC_SH_MAX WSAPOLLFD of 16 bytes */
.set SW_FRAME, 64
FUNCTION quic_shell_wait
    SENTER  SW_FRAME
    mov     x19, x0
    ldr     x20, [x1]
    add     x0, sp, #(96 + SW_FDS)         /* reuse the first poll slot before initialization */
    bl      quic_shell_now
    ldr     x13, [sp, #(96 + SW_FDS)]
    subs    x13, x20, x13
    csel    x13, xzr, x13, lo
    movz    x14, #0x8700
    movk    x14, #0x0393, lsl #16           /* 60000000 */
    cmp     x13, x14
    csel    x13, x13, x14, lo
    add     x13, x13, #999
    mov     x12, #1000
    udiv    x23, x13, x12                   /* milliseconds */
    ldr     x21, [x19, #QUIC_SH_COUNT]
    mov     x22, #0
1:  cmp     x22, x21
    b.hs    2f
    mov     x10, #QUIC_SH_STRIDE
    madd    x9, x22, x10, x19
    ldr     x9, [x9, #(QUIC_SH_SOCKETS + QUIC_SH_FD)]
    add     x10, sp, #(96 + SW_FDS)
    add     x10, x10, x22, lsl #4
    str     x9, [x10]
    mov     w11, #OS_POLLIN
    str     w11, [x10, #8]                  /* events, and revents 0 */
    add     x22, x22, #1
    b       1b
2:  cbz     x21, 3f
    add     x0, sp, #(96 + SW_FDS)
    mov     w1, w21
    mov     w2, w23
    CALL_GLOBAL WSAPoll
    cmn     w0, #1
    b.ne    9f
3:  mov     w0, w23
    CALL_GLOBAL Sleep
9:  mov     x0, #QUIC_OK
    SLEAVE  SW_FRAME
END_FUNCTION quic_shell_wait

/*
 * quic_shell_clock(tick) -> status: the monotonic time in microseconds, the
 * Unix time in seconds (GetSystemTimeAsFileTime), and 32 bytes of
 * BCryptGenRandom. x19 tick, x20 the status.
 */
FUNCTION quic_shell_clock
    SENTER  16
    mov     x19, x0
    mov     x20, #QUIC_OS_ERROR
    add     x0, x19, #QUIC_TICK_NOW
    bl      quic_shell_now
    add     x0, sp, #96
    CALL_GLOBAL GetSystemTimeAsFileTime
    ldr     x9, [sp, #96]
    movz    x10, #0x8000                    /* 116444736000000000: 1970-01-01 in 100 ns units since 1601 */
    movk    x10, #0xD53E, lsl #16
    movk    x10, #0xB1DE, lsl #32
    movk    x10, #0x019D, lsl #48
    sub     x9, x9, x10
    MOV32   x10, 10000000
    udiv    x9, x9, x10
    str     x9, [x19, #QUIC_TICK_UNIX]
    mov     x0, #0
    add     x1, x19, #QUIC_TICK_ENTROPY
    mov     w2, #32
    mov     w3, #OS_RNG_FLAGS
    CALL_GLOBAL BCryptGenRandom
    cbnz    w0, 9f
    mov     x20, #QUIC_OK
9:  mov     x0, x20
    SLEAVE  16
END_FUNCTION quic_shell_clock

/* quic_shell_close(ctx) -> status. Keep each descriptor and record the
 * native results in its retired address before publishing count zero.
 */
FUNCTION quic_shell_close
    SENTER  0
    mov     x19, x0
    ldr     x20, [x19, #QUIC_SH_COUNT]
    add     x21, x19, #QUIC_SH_SOCKETS
    cbz     x20, 2f
1:  ldr     x0, [x21, #QUIC_SH_FD]
    CALL_GLOBAL closesocket
    str     w0, [x21, #QUIC_SH_CLOSE_RC]
    CALL_GLOBAL WSACleanup
    str     w0, [x21, #QUIC_SH_CLEANUP_RC]
    add     x21, x21, #QUIC_SH_STRIDE
    sub     x20, x20, #1
    cbnz    x20, 1b
2:  str     xzr, [x19, #QUIC_SH_COUNT]
    mov     x0, #QUIC_OK
    SLEAVE  0
END_FUNCTION quic_shell_close

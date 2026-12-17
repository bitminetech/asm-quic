/* Run the linked bind body and all local helpers. Exercise Linux twice,
   with live sockets and then injected replies at the syscall boundary. */
typedef unsigned long long u64;
typedef unsigned int u32;
typedef unsigned char byte;
extern u64 quic_shell_bind(u64 *, const u64 *, u64 *);
extern u64 quic_shell_close(u64 *);

#define NONE (~0ULL)
static u64 ctx[22], result[5], addr[4];

#if defined(TEST_LINUX) && !defined(TEST_PROVIDER)
int run(void) {
    ctx[0] = sizeof ctx;
    addr[0] = 4;
    addr[2] = 0x0100007f;
    if (quic_shell_bind(ctx, addr, result) || ctx[1] != 1 || result[0] ||
        result[1] != 4 || !result[2] || result[3] != addr[2] || result[4]) return 1;
    addr[1] = result[2];
    if (quic_shell_bind(ctx, addr, result) || result[0] != NONE || result[1] == NONE ||
        result[2] || result[3] || result[4] || ctx[1] != 1) return 2;
    return quic_shell_close(ctx) || ctx[1] != 0;
}
#else
#if defined(TEST_WINDOWS) && defined(__x86_64__)
#define NATIVE __attribute__((ms_abi))
#else
#define NATIVE
#endif

#if defined(TEST_WINDOWS)
#define FD 0x1234567800000042ULL
#define FAMILY6 23
#define PROTOCOL 17
#define provider_close provider_closesocket
#elif defined(TEST_MACOS)
#define FD 123
#define FAMILY6 30
#define PROTOCOL 0
#ifdef __aarch64__
#define provider_fcntl check_fcntl
#endif
#else
#define FD 0
#define FAMILY6 10
#define PROTOCOL 0
#define provider_socket provider_SOCKET
#define provider_setsockopt provider_SETSOCKOPT
#define provider_bind provider_BIND
#define provider_getsockname provider_GETSOCKNAME
#define provider_close provider_CLOSE
#endif
#ifdef TEST_LINUX
#define TYPE 0x80802
#define OPT_LEVEL 1
#define RECV 8
#define SEND 7
#define ONLY 26
#define ERR ((u64)-4095)
#define DIRTY 0ULL
#else
#define TYPE 2
#define OPT_LEVEL 65535
#define RECV 0x1002
#define SEND 0x1001
#define ONLY 27
#define ERR 0xffffffffULL
#define DIRTY 0xdeadcafe00000000ULL
#endif

enum { START=1, SOCKET, NONBLOCK, CLOEXEC, RESET, V6ONLY, RCVBUF, SNDBUF, BIND, GET, CLOSE, CLEANUP };
static volatile u32 failure, v6, count, bad, cleanup, observed[16];

static u64 reply(u32 which) {
    if (count < 16) observed[count++] = which;
    else bad = 1;
    return DIRTY | (which == failure ? ERR : 0);
}

#ifdef TEST_WINDOWS
NATIVE u64 provider_WSAStartup(u32 version, byte *out) {
    if (version != 0x202 || ((u64)out & 7)) bad = 1;
    for (u32 i = 0; i < 408; ++i) out[i] = (byte)i;
    return reply(START);
}

NATIVE u64 provider_ioctlsocket(u64 fd, u32 cmd, const u32 *value) {
    if (fd != FD || cmd != 0x8004667e || *value != 1) bad = 1;
    return reply(NONBLOCK);
}

NATIVE u64 provider_WSAIoctl(u64 fd, u32 cmd, const u32 *input, u32 n, void *out,
                             u32 cap, u32 *written, void *overlap, void *callback) {
    if (fd != FD || cmd != 0x9800000c || *input || n != 4 || out || cap || overlap || callback)
        bad = 1;
    *written = 0;
    return reply(RESET);
}

NATIVE u64 provider_WSACleanup(void) {
    return reply(CLEANUP) | ((cleanup & 2) ? ERR : 0);
}
#endif

#ifdef TEST_MACOS
u64 provider_fcntl(u32 fd, u32 cmd, u64 arg) {
    if (fd != FD || (cmd == 4 ? arg != 4 : cmd != 2 || arg != 1)) bad = 1;
    return reply(cmd == 4 ? NONBLOCK : CLOEXEC);
}
#endif

NATIVE u64 provider_socket(u32 family, u32 kind, u32 protocol) {
    if (family != (v6 ? FAMILY6 : 2) || kind != TYPE || protocol != PROTOCOL) bad = 1;
    u64 r = reply(SOCKET);
#ifdef TEST_WINDOWS
    (void)r;
    return failure == SOCKET ? NONE : FD;
#else
    return failure == SOCKET ? r : DIRTY | FD;
#endif
}

NATIVE u64 provider_setsockopt(u64 fd, u32 level, u32 option, const u32 *val, u32 n) {
    if (fd != FD || n != 4) bad = 1;
    if (level == 41) {
        if (!v6 || option != ONLY || *val != 1) bad = 1;
        return reply(V6ONLY);
    }
    if (level != OPT_LEVEL || *val != 4194304 || (option != RECV && option != SEND)) bad = 1;
    return reply(option == RECV ? RCVBUF : SNDBUF);
}

static byte native(u32 i) {
    if (i == 2) return 0x12;
    if (i == 3) return 0xab;
    u32 first = v6 ? 8 : 4;
    if (i >= first && i < (v6 ? 24u : 8u)) return 1 + i - first;
#ifdef TEST_MACOS
    if (!i) return v6 ? 28 : 16;
    if (i == 1) return v6 ? FAMILY6 : 2;
#else
    if (!i) return v6 ? FAMILY6 : 2;
#endif
    return 0;
}

NATIVE u64 provider_bind(u64 fd, const byte *sa, u32 n) {
    if (fd != FD || n != (v6 ? 28 : 16)) bad = 1;
    for (u32 j = 0; j < n && j < 32; ++j)
        if (sa[j] != native(j)) bad = 1;
    return reply(BIND);
}

NATIVE u64 provider_getsockname(u64 fd, byte *sa, u32 *len) {
    if (fd != FD || *len != 32) bad = 1;
    *len = v6 ? 28 : 16;
    for (u32 j = 0; j < *len; ++j) sa[j] = native(j);
    sa[2] = 0xbe;
    sa[3] = 0xef;
    return reply(GET);
}

NATIVE u64 provider_close(u64 fd) {
    if (fd != FD) bad = 1;
    return reply(CLOSE) | ((cleanup & 1) ? ERR : 0);
}

static int attempt(u32 slots) {
    u32 path[16], n = 0, opened = 0, started = 0, failed = 0;
    count = bad = 0;
    for (u32 i = 0; i < 22; ++i) ctx[i] = 0x1000+i;
    for (u32 i = 0; i < 5; ++i) result[i] = 0xddddddddddddddddULL;
    ctx[0] = sizeof ctx;
    ctx[1] = slots;
    addr[0] = v6 ? 6 : 4;
    addr[1] = 0x12ab;
    for (u32 j = 0; j < 16; ++j) ((byte *)(addr+2))[j] = v6 || j < 4 ? j+1 : 0;
    u64 status = quic_shell_bind(ctx, addr, result);
    if (bad || status != (slots == 4)) return 3;
    if (slots < 4) {
#define NEED(step) do { if (!failed) { path[n++] = step; failed = failure == step; } } while (0)
#ifdef TEST_WINDOWS
        NEED(START);
        started = !failed;
#endif
        NEED(SOCKET);
        opened = !failed;
#if defined(TEST_MACOS) || defined(TEST_WINDOWS)
        NEED(NONBLOCK);
#endif
#ifdef TEST_MACOS
        NEED(CLOEXEC);
#elif defined(TEST_WINDOWS)
        if (!failed) path[n++] = RESET;
#endif
        if (v6) NEED(V6ONLY);
        if (!failed) {
            path[n++] = RCVBUF;
            path[n++] = SNDBUF;
        }
        NEED(BIND);
        NEED(GET);
        if (failed) {
            if (opened) path[n++] = CLOSE;
            if (started) path[n++] = CLEANUP;
            if (result[0] != NONE || result[1] != (opened ? FD : NONE) ||
                result[2] != (opened && (cleanup & 1) ? ERR : 0) ||
                result[3] != (started && (cleanup & 2) ? ERR : 0) || result[4] != started) return 4;
        } else {
            if (result[0] != slots || result[1] != addr[0] || result[2] != 0xbeef ||
                result[3] != addr[2] || result[4] != addr[3]) return 5;
        }
    }
    if (count != n) return 6;
    for (u32 j = 0; j < n; ++j) if (path[j] != observed[j]) return 7;
    const u32 at = 2+slots*5, success = slots < 4 && !failed;
    for (u32 j = 0; j < 22; ++j) {
        u64 want = !j ? 176 : j == 1 ? slots + success : 0x1000+j;
        if (success && j >= at && j < at+5) want = j == at ? FD : result[j-at];
        if (ctx[j] != want) return 8;
    }
    return 0;
}

int run(void) {
    for (v6 = 0; v6 < 2; ++v6)
        for (failure = 0; failure <= GET; ++failure)
            for (cleanup = 0; cleanup < 4; ++cleanup)
                for (u32 slots = 0; slots <= 4; ++slots) {
                    int rc = attempt(slots);
                    if (rc) return rc;
                }
    return 0;
}
#endif

/* Deterministic boundary results, with an additional real Linux syscall run. */
typedef unsigned long long u64;
typedef unsigned char byte;
void *memset(void *dst, int value, __SIZE_TYPE__ n) {
    byte *p = dst;
    for (__SIZE_TYPE__ i = 0; i < n; ++i) p[i] = value;
    return dst;
}
extern u64 quic_shell_clock(u64 *);
extern u64 quic_shell_wait(const u64 *, const u64 *);

#if !defined(TEST_LINUX) || defined(TEST_PROVIDER)
static volatile unsigned mode, clocks, filled, polls, sleeps, count, bad;
static volatile u64 delay;
#define NOW 123456789ULL
#define UNIX 1723456789ULL
#if defined(TEST_WINDOWS)
#define FD(i) (0x1234567800000042ULL + (i))
#else
#define FD(i) (17ULL + (i))
#endif

static void check_poll(const u64 *fds, unsigned n) {
    if (polls++ || count != n || n > 4) { ++bad; return; }
    for (unsigned j = 0; j < n; j++) {
#if defined(TEST_WINDOWS)
        if (fds[2*j] != FD(j) || (unsigned)fds[2*j+1] != 256) ++bad;
#else
        if (fds[j] != (FD(j) | (1ULL << 32))) ++bad;
#endif
    }
}

static void fill(byte *p, unsigned n) {
    for (unsigned i = 0; i < n; ++i) p[i] = (byte)(0xa0 + filled++);
}

#if defined(TEST_PROVIDER)
long provider_CLOCK_GETTIME(u64 id, u64 *ts) {
    if (id != (clocks == 0)) ++bad;
    if (++clocks == mode) return -4095;
    ts[0] = id ? 123 : UNIX;
    ts[1] = id ? 456789999 : 999999999;
    return 0;
}
long provider_GETRANDOM(byte *p, u64 n, u64 flags) {
    if (clocks != 2 || n + filled != 32 || flags) ++bad;
    if (mode == 3) return -4095;
    if (mode == 4) return 0;
    if (mode == 5) n = 1;
    if (mode == 6 && filled) return -4;
    if (mode == 6) n = 11;
    fill(p, n);
    return n;
}
long provider_PPOLL(const u64 *fds, u64 n, const u64 *ts, u64 mask, u64 size) {
    check_poll(fds, n);
    if (mask || size != 8 || ts[0] != delay / 1000000 || ts[1] != delay % 1000000 * 1000) ++bad;
    return mode == 7 ? -4 : 0;
}
#elif defined(TEST_MACOS)
u64 provider_clock_gettime_nsec_np(unsigned id) {
    if (id != (clocks ? 0 : 6)) ++bad;
    if (++clocks == mode) return 0;
    return id ? NOW * 1000 + 999 : UNIX * 1000000000 + 999999999;
}
u64 provider_getentropy(byte *p, u64 n) {
    if (clocks != 2 || n != 32) ++bad;
    if (mode == 3) return ~0ULL;
    fill(p, n);
    return 0xfeed000000000000ULL;
}
int provider_poll(const u64 *fds, unsigned n, unsigned ms) {
    check_poll(fds, n);
    if (ms != (delay + 999) / 1000) ++bad;
    return mode == 7 ? -1 : 0;
}
#else
#ifdef __x86_64__
#define NATIVE __attribute__((ms_abi))
#else
#define NATIVE
#endif
NATIVE int provider_QueryPerformanceCounter(u64 *v) {
    *v = NOW * 10 + 9;
    ++clocks;
    return 1;
}
NATIVE int provider_QueryPerformanceFrequency(u64 *v) { *v = 10000000; return 1; }
NATIVE void provider_GetSystemTimeAsFileTime(u64 *v) {
    *v = (UNIX + 11644473600ULL) * 10000000 + 9999999;
    ++clocks;
}
NATIVE u64 provider_BCryptGenRandom(u64 key, byte *p, unsigned n, unsigned flags) {
    if (clocks != 2 || key || flags != 2 || n != 32) ++bad;
    if (mode == 3) return 0xc0000001;
    fill(p, n);
    return 0xfeed000000000000ULL;
}
NATIVE int provider_WSAPoll(const u64 *fds, unsigned n, unsigned ms) {
    check_poll(fds, n);
    if (!n || ms != (delay + 999) / 1000) ++bad;
    return mode == 7 ? -1 : 0;
}
NATIVE void provider_Sleep(unsigned ms) {
    if (sleeps++ || ms != (delay + 999) / 1000) ++bad;
}
#endif

int run(void) {
    for (mode = 0; mode <= 6; ++mode) {
        unsigned error = mode == 3;
#if !defined(TEST_WINDOWS)
        error |= mode == 1 || mode == 2;
#endif
#if defined(TEST_PROVIDER)
        error |= mode == 4 || mode == 6;
#endif
        clocks = filled = 0;
        u64 tick[8];
        for (unsigned j = 0; j < 8; ++j) tick[j] = 0xfee1dead;
        if (quic_shell_clock(tick+1) != (error ? 9 : 0)) return 1;
        if (bad || tick[0] != 0xfee1dead || tick[7] != 0xfee1dead) return 2;
        if (error) {
            if (clocks != (mode == 1 ? 1U : 2U) || filled != (mode == 6 ? 11U : 0U)) return 3;
        } else {
            if (tick[1] != NOW || tick[2] != UNIX || filled != 32) return 4;
            for (unsigned j = 0; j < 32; ++j)
                if (((byte *)(tick+3))[j] != 0xa0 + j) return 5;
        }
    }
    const u64 deadlines[] = {0, NOW-1, NOW, NOW+1, NOW+999, NOW+1000, NOW+1001,
                             NOW+999999, NOW+60000000, NOW+60000001, ~0ULL};
    for (count = 0; count <= 4; ++count) {
        u64 ctx[22] = {176, count};
        for (unsigned i = 0; i < count; ++i) ctx[2+5*i] = FD(i);
        for (unsigned j = 0; j < sizeof(deadlines)/sizeof(*deadlines); ++j) {
            for (unsigned k = 0; k < 3; ++k) {
                mode = k == 2 ? 7 : k;
                clocks = polls = sleeps = 0;
                u64 until = deadlines[j];
                delay = until < NOW ? 0 : until - NOW > 60000000 ? 60000000 : until - NOW;
                if (quic_shell_wait(ctx, &until) || bad || clocks != 1 || until != deadlines[j]) return 6;
#if defined(TEST_WINDOWS)
                if (polls != (count != 0) || sleeps != (!count || mode == 7)) return 7;
#else
                if (polls != (mode != 1) || sleeps) return 8;
#endif
                for (unsigned i = 0; i < 22; ++i) {
                    u64 v = i == 0 ? 176 : i == 1 ? count :
                        ((i-2)%5 == 0 && (i-2)/5 < count ? FD((i-2)/5) : 0);
                    if (ctx[i] != v) return 9;
                }
            }
        }
    }
    return 0;
}
#else
int run(void) {
    u64 first[6], second[6], ctx[22] = {176}, deadline = 0;
    if (quic_shell_clock(first) || quic_shell_wait(ctx, &deadline) || quic_shell_clock(second)) return 10;
    if (second[0] < first[0] || !first[1] || !second[1]) return 11;
    return 0;
}
#endif

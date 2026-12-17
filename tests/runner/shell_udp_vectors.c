/* Run the linked UDP pair and both address converters under the core ABI.
   Linux also gets a separate build with deterministic syscall replies. */
typedef unsigned long long u64;
typedef unsigned char byte;
extern u64 quic_shell_send(const u64 *, const u64 *);
extern u64 quic_shell_receive(const u64 *, u64 *);

void *memset(void *dst, int value, __SIZE_TYPE__ n) {
    byte *p = dst;
    for (__SIZE_TYPE__ i = 0; i < n; ++i) p[i] = value;
    return dst;
}

#if defined(TEST_WINDOWS) && defined(__x86_64__)
#define NATIVE __attribute__((ms_abi))
#else
#define NATIVE
#endif

#if defined(TEST_WINDOWS)
#define FD 0x1234567800000042ULL
#define FLAGS 0
#define V6 23
#elif defined(TEST_MACOS)
#define FD 123
#define FLAGS 128
#define V6 30
#else
#define FD 0x7ffffffe
#define FLAGS 64
#define V6 10
#define provider_sendto provider_SENDTO
#define provider_recvfrom provider_RECVFROM
#endif

static u64 ctx[22], actions[64], events[300];
static volatile unsigned sent, received, bad, v6, count;

static byte native(unsigned i) {
    if (i == 2) return 0x12;
    if (i == 3) return 0xab;
    unsigned start = v6 ? 8 : 4;
    if (i >= start && i < (v6 ? 24u : 8u)) return 1 + i - start;
#ifdef TEST_MACOS
    if (i == 0) return v6 ? 28 : 16;
    if (i == 1) return v6 ? V6 : 2;
#else
    if (i == 0) return v6 ? V6 : 2;
#endif
    return 0;
}

NATIVE long provider_sendto(u64 fd, const byte *data, u64 n, unsigned flags,
                            const byte *address, unsigned length) {
    unsigned i = sent++;
    if (i > 1 || fd != FD + i || n != (i ? 0 : 5) || flags != FLAGS ||
        length != (v6 ? 28u : 16u)) ++bad;
    for (unsigned j = 0; j < length && j < 32; ++j)
        if (address[j] != native(j)) ++bad;
    for (unsigned j = 0; j < n && j < 5; ++j)
        if (data[j] != 30 + j) ++bad;
    return i ? 0 : -1;
}

NATIVE long provider_recvfrom(u64 fd, byte *data, u64 n, unsigned flags,
                              byte *address, unsigned *length) {
    unsigned i = received++;
    if (i > 1 || fd != FD + i || n != 2048 || flags != FLAGS || *length != 32) ++bad;
    if (!i || i > 1) {
#if defined(TEST_LINUX)
        return -4095;
#elif defined(TEST_WINDOWS)
        return 0x12345678ffffffffL;
#else
        return -1;
#endif
    }
    *length = v6 ? 28 : 16;
    for (unsigned j = 0; j < *length; ++j) address[j] = native(j);
    for (unsigned j = 0; j < count; ++j) data[j] = (byte)(3 + j);
    return count;
}

static void make_send(u64 *a, u64 id, unsigned n) {
    a[0] = n ? 72 : 64;
    a[1] = 1;
    a[2] = id;
    a[3] = v6 ? 6 : 4;
    a[4] = 0x12ab;
    for (unsigned j = 0; j < (v6 ? 16u : 4u); ++j) ((byte *)(a+5))[j] = 1 + j;
    a[7] = n;
    for (unsigned j = 0; j < n; ++j) ((byte *)(a+8))[j] = 30 + j;
}

int run(void) {
    ctx[0] = sizeof(ctx);
    ctx[1] = 2;
    ctx[2] = FD;
    ctx[7] = FD + 1;
    for (v6 = 0; v6 < 2; ++v6) {
        sent = 0;
        actions[0] = sizeof(actions);
        actions[1] = 48;
        actions[2] = 0;
        if (quic_shell_send(ctx, actions) || sent) return 1;
        actions[2] = 72 + 24 + 64 + 64;
        make_send(actions + 6, 0, 5);
        actions[15] = 24;
        actions[16] = 2;
        make_send(actions + 18, ~0ULL, 0);
        make_send(actions + 26, 1, 0);
        if (quic_shell_send(ctx, actions) || bad) return 2;
#if !defined(TEST_LINUX) || defined(TEST_PROVIDER)
        if (sent != 2) return 3;
#endif
        unsigned sizes[] = {0, 1, 7, 8, 9, 1200, 2048};
        for (unsigned k = 0; k < sizeof(sizes)/sizeof(sizes[0]); ++k) {
            count = sizes[k];
            for (unsigned shortfall = 0; shortfall < 2; ++shortfall) {
                received = 0;
                memset(events, 0xaa, sizeof(events));
                events[0] = 48 + 64 + 2112 - shortfall;
                events[1] = 48;
                events[2] = 64;
                events[6] = 64;
                events[7] = 1;
                events[8] = 0;
                events[9] = 4;
                events[10] = 42;
                events[11] = events[12] = events[13] = 0;
                if (quic_shell_receive(ctx, events) || bad) return 4;
                if (events[0] != 2224 - shortfall || events[1] != 48 ||
                    events[3] != 0xaaaaaaaaaaaaaaaaULL || events[6] != 64 || events[13] ||
                    events[278] != 0xaaaaaaaaaaaaaaaaULL) return 5;
#if !defined(TEST_LINUX) || defined(TEST_PROVIDER)
                if (received != (shortfall ? 0u : 2u)) return 6;
                if (!shortfall) {
                    u64 *ev = events + 14;
                    if (ev[0] != ((64 + count + 7) & ~7u) || events[2] != 64 + ev[0] ||
                        ev[1] != 1 || ev[2] != 1 || ev[3] != (v6 ? 6u : 4u) ||
                        ev[4] != 0x12ab || ev[7] != count) return 7;
                    for (unsigned j = 0; j < 16; ++j)
                        if (((byte *)(ev+5))[j] != (v6 || j < 4 ? 1 + j : 0)) return 8;
                    for (unsigned j = 0; j < count; ++j)
                        if (((byte *)(ev+8))[j] != (byte)(3 + j)) return 9;
                    continue;
                }
#endif
                if (events[2] != 64 || events[14] != 0xaaaaaaaaaaaaaaaaULL) return 10;
            }
        }
    }
    return 0;
}

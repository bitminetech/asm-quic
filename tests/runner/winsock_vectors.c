/* Drive the linked Windows helpers through their import thunks.
 * Deliberately leave nonzero bits above each 32-bit native return. */
typedef unsigned long long u64;
typedef unsigned int u32;
#ifdef __x86_64__
#define WIN __attribute__((ms_abi))
#else
#define WIN
#endif
extern u64 quic_shell_wsa_start(void);
extern u64 quic_shell_no_connreset(const u64 *, u64 *);
static volatile u64 expected, answer, calls, bad;

WIN u64 startup(u64 version, volatile unsigned char *data) {
    ++calls;
    if (version != 0x202 || ((u64)data & 7)) ++bad;
    for (int i = 0; i < 408; ++i) data[i] = (unsigned char)(0xa5 ^ i);
    return answer;
}

WIN u64 control(u64 fd, u64 code, const u32 *input, u64 size, void *out,
                u64 len, u32 *bytes, void *overlapped, void *completion) {
    ++calls;
    if (fd != expected || code != 0x9800000cu || size != 4 || *input != 0 ||
        out || len || overlapped || completion || ((u64)bytes & 3)) ++bad;
    *bytes = 0xcafebabeu;
    return answer;
}

extern u64 quic_shell_now(u64 *);
static volatile u64 ticks, rate, first;

WIN u64 counter(u64 *word) {
    if (calls != 0 || ((u64)word & 7)) ++bad;
    first = (u64)word;
    ++calls;
    *word = ticks;
    return 0xf00d000000000001ULL;
}

WIN u64 frequency(u64 *word) {
    if (calls != 1 || ((u64)word & 7) || first == (u64)word) ++bad;
    ++calls;
    *word = rate;
    return 0xabcd000000000001ULL;
}

int run(void) {
    static const u64 samples[][3] = {
        {0ULL, 10000000ULL, 0ULL},
        {1ULL, 1ULL, 1000000ULL},
        {1ULL, 3ULL, 333333ULL},
        {2ULL, 3ULL, 666666ULL},
        {4999999ULL, 5000000ULL, 999999ULL},
        {10000000ULL, 10000000ULL, 1000000ULL},
        {9223372036854775807ULL, 10000000ULL, 922337203685477580ULL},
        {18446744073709ULL, 1ULL, 18446744073709000000ULL},
        {9223372036854775807ULL, 500000ULL, 18446744073709551614ULL},
        {8983564363896282ULL, 18446744073709ULL, 486999999ULL},
    };
    const u64 errors[] = {0, 10091, 10092, 10036, 10067, 10014};
    const u64 handles[] = {0, 1, 0x1234567800000000ULL, 0xfffffffffffffffeULL};
    for (unsigned i = 0; i < sizeof(errors)/sizeof(errors[0]); ++i) {
        answer = 0xfeedface00000000ULL | errors[i];
        calls = 0;
        if (quic_shell_wsa_start() != errors[i] || calls != 1 || bad) return 1;
    }
    for (unsigned i = 0; i < sizeof(handles)/sizeof(handles[0]); ++i) {
        for (unsigned k = 0; k < 2; ++k) {
            u64 args[] = {0xdeadbeef, handles[i], ~handles[i], 0xc001};
            expected = handles[i];
            answer = 0xbaadf00d00000000ULL | (k ? 0xffffffffu : 0);
            calls = 0;
            if (quic_shell_no_connreset(args + 1, args + 2) || calls != 1 || bad) return 2;
            if (args[1] != expected || args[2] != (u32)answer ||
                args[0] != 0xdeadbeef || args[3] != 0xc001) return 3;
        }
    }
    for (unsigned i = 0; i < sizeof(samples)/sizeof(samples[0]); ++i) {
        u64 output[3] = {1, ~samples[i][2], 3};
        ticks = samples[i][0];
        rate = samples[i][1];
        calls = 0;
        if (quic_shell_now(output + 1) || calls != 2 || bad) return 4;
        if (output[0] != 1 || output[1] != samples[i][2] || output[2] != 3) return 5;
    }
    return 0;
}

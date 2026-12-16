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

int run(void) {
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
    return 0;
}

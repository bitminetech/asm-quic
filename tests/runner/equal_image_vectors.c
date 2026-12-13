typedef unsigned long long word;
typedef unsigned char byte;

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif
extern CORE_ABI word quic_equal(const byte *, const byte *, const word *, word *);

static int check(const byte *a, const byte *b, word count, word expected) {
    const word guard = 0x159ace02468bdf37ULL;
    _Alignas(8) word length[3] = {guard, count, guard};
    _Alignas(8) word equal[3] = {guard, guard, guard};

    if (quic_equal(a, b, length + 1, equal + 1) != 0) return 1;
    if (equal[0] != guard || equal[1] != expected || equal[2] != guard) return 2;
    if (length[0] != guard || length[1] != count || length[2] != guard) return 3;
    return 0;
}

int run(void) {
    _Alignas(8) byte a[64];
    _Alignas(8) byte b[64];
    _Alignas(8) byte overlap[72];

    int result = check((const byte *)0, (const byte *)0, 0, 1);
    if (result) return result;
    for (unsigned i = 0; i < 64; ++i)
        a[i] = b[i] = (byte)(239 * i + 61);
    for (unsigned i = 0; i < 72; ++i)
        overlap[i] = (byte)(13 * (i % 8) + 42);

    for (unsigned n = 0; n <= 64; ++n) {
        result = check(a, b, n, 1);
        if (result) return result;
        result = check(a, a, n, 1);
        if (result) return result;
        result = check(overlap, overlap + 8, n, 1);
        if (result) return result;
        result = check(overlap + 8, overlap, n, 1);
        if (result) return result;
        if (n < 64) {
            b[n] ^= 0x80;
            result = check(a, b, n, 1);
            b[n] ^= 0x80;
            if (result) return result;
        }
        for (unsigned i = 0; i < n; ++i) {
            b[i] ^= 0x80;
            result = check(a, b, n, 0);
            if (result) return result;
            if (b[i] != (byte)((239 * i + 61) ^ 0x80)) return 4;
            b[i] ^= 0x80;
        }
    }
    overlap[71] ^= 1;
    result = check(overlap, overlap + 8, 64, 0);
    if (result) return result;
    result = check(overlap + 8, overlap, 64, 0);
    if (result) return result;
    for (unsigned i = 0; i < 64; ++i)
        if (a[i] != (byte)(239 * i + 61) || b[i] != a[i]) return 5;
    for (unsigned i = 0; i < 72; ++i)
        if (overlap[i] != (byte)((13 * (i % 8) + 42) ^ (i == 71))) return 6;
    return 0;
}

#ifdef __APPLE__
int main(void) {
    return run();
}
#endif

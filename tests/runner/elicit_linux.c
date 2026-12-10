typedef unsigned long long u64;
extern u64 quic_elicit(u64 *flags);

struct vector { u64 before, after; };

static const struct vector vectors[] = {
    {0, 6}, {1, 7}, {2, 6}, {4, 6}, {6, 6},
    {0x8000000000000001ULL, 0x8000000000000007ULL},
    {0xfffffffffffffff9ULL, 0xffffffffffffffffULL},
    {0xffffffffffffffffULL, 0xffffffffffffffffULL}
};

int run(void) {
    for (unsigned i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        u64 words[] = {0x0123456789abcdefULL, vectors[i].before, 0xfedcba9876543210ULL};
        if (quic_elicit(&words[1]) != 0 || words[1] != vectors[i].after)
            return 1;
        if (words[0] != 0x0123456789abcdefULL || words[2] != 0xfedcba9876543210ULL)
            return 2;
    }
    return 0;
}

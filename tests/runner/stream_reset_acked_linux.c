typedef unsigned long long u64;
extern u64 quic_stream_reset_acked(u64 *flags);

struct vector { u64 before, after; };

/* Expected words follow the S_FLAGS and SF_FIN_ACKED requirements. */
static const struct vector vectors[] = {
    {0, 64}, {1, 65}, {32, 96}, {64, 64}, {128, 192},
    {0x8000000000000001ULL, 0x8000000000000041ULL},
    {0xffffffffffffffbfULL, 0xffffffffffffffffULL},
    {0xffffffffffffffffULL, 0xffffffffffffffffULL}
};

int run(void) {
    for (unsigned i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        u64 words[] = {0x0123456789abcdefULL, vectors[i].before, 0xfedcba9876543210ULL};
        if (quic_stream_reset_acked(&words[1]) != 0 || words[1] != vectors[i].after)
            return 1;
        if (words[0] != 0x0123456789abcdefULL || words[2] != 0xfedcba9876543210ULL)
            return 2;
    }
    return 0;
}

/* Focused boundary cases for the RFC 9002 duration with exponential backoff. */
typedef unsigned long long u64;
typedef unsigned __int128 u128;

extern u64 quic_pto_period(const void *, const u64 *, u64 *);

enum { DELAY = 0x830 / 8, SMOOTH = 0x8e0 / 8, VARIANCE = 0x8e8 / 8,
       COUNT = 0x8f8 / 8, CONNECTION_WORDS = 0x9d8 / 8 };

struct vector { u64 space, smooth, variance, delay, count; };
static const struct vector vectors[] = {
    {0, 333000, 166500, 25000, 0},
    {1, 100, 249, ~0ULL, 0},
    {2, 100, 249, 17, 1},
    {2, 100, 250, 17, 16},
    {2, 100, 251, 17, 17},
    {2, 100, 251, 17, 64},
    {2, 100, 251, 17, 65},
    {2, 100, 251, 17, ~0ULL},
    {0, 0, 0, 0, 54},
    {0, 0, 0, 0, 55},
    {0, 0, 0, 0, 63},
    {3, 0, 0, 0, 0},
    {~0ULL, 0, 0, 0, 0},
    {0, 3, (1ULL << 62) - 1, 0, 0},
    {0, 0, 1ULL << 62, 0, 0},
    {0, ~0ULL - 1000, 0, 0, 0},
    {0, ~0ULL - 999, 0, 0, 0},
    {2, ~0ULL - 1000, 0, 1, 0},
    {1, 0, 0, ~0ULL, 0},
    {0, (~0ULL >> 17) - 1000, 0, 0, 17},
    {0, (~0ULL >> 17) - 999, 0, 0, 17},
};

static int check(const struct vector *v) {
    const u64 poison = 0xfeedfeedfeedfeedULL;
    u64 record[CONNECTION_WORDS + 2];
    u64 *conn = record + 1;
    for (unsigned i = 0; i < CONNECTION_WORDS + 2; ++i)
        record[i] = poison;
    conn[DELAY] = v->delay;
    conn[SMOOTH] = v->smooth;
    conn[VARIANCE] = v->variance;
    conn[COUNT] = v->count;
    u128 var = (u128)4 * v->variance;
    u128 expected = v->smooth + (var < 1000 ? 1000 : var);
    if (v->space == 2) expected += v->delay;
    if (expected <= ~0ULL && v->count < 64)
        expected <<= v->count;
    u64 space = v->space;
    u64 guarded_output[3] = {poison, poison, poison};
    u64 status = quic_pto_period(conn, &space, guarded_output + 1);
    if (v->space > 2 || v->count >= 64 || expected > ~0ULL) {
        if (status != 2 || guarded_output[1] != poison) return 1;
    } else if (status != 0 || guarded_output[1] != expected) return 2;
    if (space != v->space || record[0] != poison || record[CONNECTION_WORDS + 1] != poison ||
        guarded_output[0] != poison || guarded_output[2] != poison) return 3;
    for (unsigned i = 0; i < CONNECTION_WORDS; ++i) {
        u64 want = i == DELAY ? v->delay : i == SMOOTH ? v->smooth :
                   i == VARIANCE ? v->variance : i == COUNT ? v->count : poison;
        if (conn[i] != want) return 4;
    }
    return 0;
}

static u64 next(u64 *seed) {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    return *seed;
}

int run(void) {
    for (unsigned i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        int result = check(&vectors[i]);
        if (result) return result;
    }
    u64 seed = 0xafbc6e912489ae17ULL;
    for (unsigned i = 0; i < 4096; ++i) {
        u64 space = next(&seed) & 3;
        unsigned shift = 10 * (i & 3);
        u64 smooth = next(&seed) >> shift;
        u64 variance = next(&seed) >> shift;
        u64 delay = next(&seed) >> shift;
        u64 count = next(&seed) & 127;
        struct vector v = {space, smooth, variance, delay, count};
        int result = check(&v);
        if (result) return result + 4;
    }
    return 0;
}

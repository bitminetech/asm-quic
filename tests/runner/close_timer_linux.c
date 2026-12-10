typedef unsigned long long u64;
typedef unsigned __int128 u128;

extern u64 quic_close_timer(void *, const u64 *);

enum {
    DELAY = 0x830 / 8, SMOOTH = 0x8e0 / 8, VARIANCE = 0x8e8 / 8,
    COUNT = 0x8f8 / 8, LOSS = 0x900 / 8, CLOSE = 0x920 / 8,
    PING = 0x928 / 8, CONNECTION_WORDS = 0x9d8 / 8
};

#define NONE (~0ULL)
#define LAST_FINITE (NONE - 1)

struct vector { u64 now, smooth, variance, delay, count; };
static const struct vector vectors[] = {
    {0, 0, 0, 0, 0},
    {1000, 333000, 166500, 25000, NONE},
    {1000, 100, 249, 17, 1},
    {1000, 100, 250, 17, 16},
    {1000, 100, 251, 17, 17},
    {0, 0, 1ULL << 62, 0, 0},       /* variance scaling overflows */
    {0, NONE - 999, 0, 0, 0},       /* smooth addition overflows */
    {0, NONE - 1000, 0, 1, 0},      /* ACK delay addition overflows */
    {0, NONE - 1000, 0, 0, 0},      /* PTO fits, twice the PTO overflows */
    {0, NONE / 3 - 999, 0, 0, 0},   /* twice the PTO fits, triple overflows */
    {NONE - 2999, 0, 0, 0, 0},      /* clock plus three PTOs overflows */
    {NONE - 1999, 0, 0, 0, 0},      /* clock plus two PTOs overflows */
    {NONE - 999, 0, 0, 0, 0},       /* clock plus one PTO overflows */
    {NONE - 3000, 0, 0, 0, 0},      /* reserved NONE timestamp */
    {NONE - 3001, 0, 0, 0, 0},      /* last finite timestamp */
    {NONE - 3002, 0, 0, 0, 0},      /* largest unclamped deadline in this series */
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
    const u128 var = (u128)4 * v->variance;
    const u128 period = v->smooth + (var < 1000 ? 1000 : var) + v->delay;
    const u128 timestamp = v->now + 3 * period;
    const u64 expected = timestamp > LAST_FINITE ? LAST_FINITE : timestamp;
    u64 clock[3] = {poison, v->now, poison};
    if (quic_close_timer(conn, clock + 1)) return 1;
    if (clock[0] != poison || clock[1] != v->now || clock[2] != poison ||
        record[0] != poison || record[CONNECTION_WORDS + 1] != poison) return 2;
    for (unsigned i = 0; i < CONNECTION_WORDS; ++i) {
        u64 want = i == DELAY ? v->delay : i == SMOOTH ? v->smooth :
                   i == VARIANCE ? v->variance : i == COUNT ? 0 :
                   i == LOSS || i == PING ? NONE : i == CLOSE ? expected : poison;
        if (conn[i] != want) return 3;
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
        unsigned shift = 10 * (i & 3);
        u64 now = next(&seed) >> shift;
        u64 smooth = next(&seed) >> shift;
        u64 variance = next(&seed) >> shift;
        u64 delay = next(&seed) >> shift;
        u64 count = next(&seed);
        struct vector v = {now, smooth, variance, delay, count};
        int result = check(&v);
        if (result) return result + 3;
    }
    return 0;
}

/* RTT estimates use widened arithmetic from RFC 9002 and verified erratum 7539. */
typedef unsigned long long u64;
typedef unsigned __int128 u128;

extern u64 quic_rtt_sample(void *, const u64 *, const u64 *, const u64 *);

enum {
    FLAGS = 0x48 / 8, CAP = 0x830 / 8, LATEST = 0x8d0 / 8,
    MINIMUM, SMOOTHED, VARIANCE, FIRST, CONNECTION_WORDS = 0x9d8 / 8,
};

struct vector { u64 first, minimum, smoothed, variance, flags, cap, latest, delay, now; };
static const struct vector vectors[] = {
    {~0ULL, 200, 300, 400, 8, 1, 101, ~0ULL, 501},
    {~0ULL, 200, 300, 400, 0, 0, ~0ULL, 0, ~0ULL},
    {100, 100, 150, 15, 0, 12, 200, 100, 501},
    {100, 100, 150, 15, 8, 12, 200, 100, 501},
    {100, 100, 150, 15, 8, 12, 200, 10, 501},
    {100, 100, 150, 15, 0, 12, 200, 101, 501},
    {100, 300, 150, 15, 7, 12, 200, 100, 501},
    {100, 300, 150, 15, ~0ULL, 12, 200, 100, 501},
    {1, ~0ULL - 2, ~0ULL, ~0ULL, 0, ~0ULL, ~0ULL, ~0ULL, 1},
    {1, ~0ULL - 2, ~0ULL, ~0ULL, 8, 2, ~0ULL, ~0ULL, 1},
    {1, 0, 0, ~0ULL, 0, ~0ULL, ~0ULL, 0, 1},
    {1, 0, ~0ULL, ~0ULL, 0, ~0ULL, 0, 0, 1},
    {1, 0, 0, 0, 0, 0, 0, 0, 0},
};

static int check(const struct vector *v) {
    const u64 guard = 0xafafafafafafafafULL;
    u64 guarded[CONNECTION_WORDS + 2];
    u64 *conn = guarded + 1;
    u64 latest = v->latest, delay = v->delay, now = v->now;
    u64 minimum = v->minimum, smoothed = v->smoothed, variance = v->variance, first = v->first;
    for (unsigned i = 0; i < CONNECTION_WORDS + 2; ++i)
        guarded[i] = guard;
    conn[FLAGS] = v->flags;
    conn[CAP] = v->cap;
    conn[MINIMUM] = minimum;
    conn[SMOOTHED] = smoothed;
    conn[VARIANCE] = variance;
    conn[FIRST] = first;
    if (first == ~0ULL) {
        first = now;
        minimum = smoothed = latest;
        variance = latest / 2;
    } else {
        if (latest < minimum) minimum = latest;
        u64 capped = (v->flags & 8) && v->cap < delay ? v->cap : delay;
        u64 adjusted = (u128)minimum + capped <= latest ? latest - capped : latest;
        u64 delta = smoothed < adjusted ? adjusted - smoothed : smoothed - adjusted;
        variance = ((u128)3 * variance + delta) / 4;
        smoothed = ((u128)7 * smoothed + adjusted) / 8;
    }
    if (quic_rtt_sample(conn, &latest, &delay, &now) != 0) return 1;
    if (latest != v->latest || delay != v->delay || now != v->now) return 2;
    for (unsigned i = 0; i < CONNECTION_WORDS; ++i) {
        u64 expected = i == FLAGS ? v->flags : i == CAP ? v->cap :
            i == LATEST ? latest : i == MINIMUM ? minimum : i == SMOOTHED ? smoothed :
            i == VARIANCE ? variance : i == FIRST ? first : guard;
        if (conn[i] != expected) return 3;
    }
    if (guarded[0] != guard || guarded[CONNECTION_WORDS + 1] != guard) return 4;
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
    u64 seed = 0x3b8b2406be7b2e91ULL;
    for (unsigned i = 0; i < 4096; ++i) {
        struct vector v = {next(&seed), next(&seed), next(&seed), next(&seed),
                           next(&seed), next(&seed), next(&seed), next(&seed), next(&seed)};
        int result = check(&v);
        if (result) return result + 4;
    }
    return 0;
}

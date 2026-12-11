typedef unsigned long long u64;
typedef unsigned __int128 u128;

extern u64 quic_set_loss_timer(void *, const u64 *);

enum {
    STATE = 8 / 8, ROLE = 16 / 8, FLAGS = 72 / 8,
    SPACE_FIRST = 344 / 8, SPACE_STRIDE = 496 / 8,
    LOSS_TIME = 56 / 8, LAST_SENT = 64 / 8, IN_FLIGHT = 488 / 8,
    DELAY = 0x830 / 8, SMOOTH = 0x8e0 / 8, VARIANCE = 0x8e8 / 8,
    COUNT = 0x8f8 / 8, TIMER = 0x900 / 8, CONNECTION_WORDS = 0x9d8 / 8
};

#define NONE (~0ULL)

static unsigned space_word(unsigned space, unsigned field) {
    return SPACE_FIRST + space * SPACE_STRIDE + field;
}

static u64 earlier(u64 a, u64 b) {
    return a < b ? a : b;
}

static u64 deadline(const u64 *conn, u64 origin, unsigned space) {
    u128 variance = (u128)4 * conn[VARIANCE];
    u128 duration = conn[SMOOTH] + (variance > 1000 ? variance : 1000);
    if (space == 2) duration += conn[DELAY];
    duration <<= earlier(conn[COUNT], 16);
    u128 time = origin + duration;
    return time > NONE - 1 ? NONE - 1 : (u64)time;
}

static u64 reference(const u64 *conn, u64 now) {
    u64 time = NONE;
    for (unsigned space = 0; space < 3; ++space)
        time = earlier(time, conn[space_word(space, LOSS_TIME)]);
    if (time != NONE || conn[STATE] >= 3) return time;
    for (unsigned space = 0; space < 3; ++space)
        if (conn[space_word(space, IN_FLIGHT)] && (space != 2 || (conn[FLAGS] & 8)))
            time = earlier(time, deadline(conn, conn[space_word(space, LAST_SENT)], space));
    if (time == NONE && conn[ROLE] == 0 && !(conn[FLAGS] & 8))
        time = deadline(conn, now, 0);
    return time;
}

static u64 next(u64 *seed) {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    return *seed;
}

int run(void) {
    const u64 guard = 0x7536f413704e62d0ULL;
    u64 seed = 0x715cea480f432bd9ULL;
    for (unsigned i = 0; i < 4096; ++i) {
        u64 record[CONNECTION_WORDS + 2], copy[CONNECTION_WORDS];
        u64 *conn = record + 1;
        record[0] = record[CONNECTION_WORDS + 1] = guard;
        for (unsigned j = 0; j < CONNECTION_WORDS; ++j) conn[j] = next(&seed);
        u64 clock[3] = {guard, next(&seed), guard};
        unsigned shift = 13 * ((i >> 8) & 3);
        conn[STATE] = (i >> 5) % 5;
        conn[ROLE] = (i >> 4) & 1;
        conn[FLAGS] = (next(&seed) & ~8ULL) | ((i & 8) ? 8 : 0);
        conn[SMOOTH] = next(&seed) >> shift;
        conn[VARIANCE] = next(&seed) >> shift;
        conn[DELAY] = next(&seed) >> shift;
        conn[COUNT] = (i >> 5) % 20;
        for (unsigned space = 0; space < 3; ++space) {
            conn[space_word(space, LOSS_TIME)] = ((i >> 9) & 7) == (1U << space) ? next(&seed) : NONE;
            conn[space_word(space, LAST_SENT)] = next(&seed) >> shift;
            conn[space_word(space, IN_FLIGHT)] = (i >> space) & 1;
        }
        if (i < 4) {
            /* Exact finite boundary, reserved NONE, addition overflow and PTO overflow. */
            conn[STATE] = 1;
            conn[ROLE] = 0;
            conn[FLAGS] &= ~8ULL;
            conn[COUNT] = 0;
            conn[SMOOTH] = i == 3 ? NONE - 999 : 0;
            conn[VARIANCE] = 0;
            for (unsigned space = 0; space < 3; ++space)
                conn[space_word(space, IN_FLIGHT)] = 0;
            clock[1] = NONE - 1001 + i;
        }
        u64 now = clock[1];
        for (unsigned j = 0; j < CONNECTION_WORDS; ++j) copy[j] = conn[j];
        copy[TIMER] = reference(copy, now);
        if (quic_set_loss_timer(conn, clock + 1)) return 1;
        if (record[0] != guard || record[CONNECTION_WORDS + 1] != guard ||
            clock[0] != guard || clock[1] != now || clock[2] != guard) return 2;
        for (unsigned j = 0; j < CONNECTION_WORDS; ++j)
            if (conn[j] != copy[j]) return j == TIMER ? 3 : 4;
    }
    return 0;
}

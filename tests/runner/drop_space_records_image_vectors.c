/* Independent sent-ring retirement oracle. No libc required by the image runner. */
typedef unsigned long long word;
enum {
    CONN = 1480, STREAM = 4000, HEAP = 4352, RING = HEAP + 16,
    SIZE = HEAP + 65536, GUARD = 4, WORDS = SIZE / 8 + 2 * GUARD,
    LIVE = 1, ELICIT = 2, FLIGHT = 4
};
static volatile word actual[WORDS], expected[WORDS];
extern word quic_drop_space_records(word *, const word *);

static int one(unsigned cap, unsigned head, unsigned count, unsigned space, unsigned phase)
{
    volatile word *state = expected + GUARD;
    volatile word *conn = state + CONN / 8;
    volatile word *ring = state + RING / 8;
    word request[] = { 37, CONN, space, 83 };
    unsigned first_live = count;
    word remaining = 0;

    for (unsigned i = 0; i < WORDS; ++i)
        expected[i] = 0x4c58d7ee976a45d1ULL ^ ((word)i * 104729 + phase);
    state[0] = SIZE;
    state[1] = 1;
    state[912 / 8] = CONN;
    state[920 / 8] = 1;
    state[928 / 8] = STREAM;
    state[936 / 8] = 1;
    state[944 / 8] = HEAP;
    state[952 / 8] = state[960 / 8] = 65536;
    for (unsigned i = 0; i < 64; ++i) state[968 / 8 + i] = ~0ULL;
    state[HEAP / 8] = 16;
    conn[0] = 0x100000001ULL;
    conn[2192 / 8] = cap ? RING : 0;
    conn[2200 / 8] = cap;
    conn[2208 / 8] = head;
    conn[2216 / 8] = count;
    conn[2224 / 8] = 0;
    for (unsigned k = 0; k < 3; ++k) {
        conn[(344 + 496 * k) / 8] = k == space && (phase & 1) ? 4 : 0;
        conn[(344 + 496 * k + 488) / 8] = 0;
        if (cap) ring[cap * 16 + k] = 0;
    }
    for (unsigned j = 0; j < cap; ++j) {
        volatile word *rec = ring + ((head + j) % cap) * 16;
        unsigned which = phase == 1 ? (space + 1) % 3 :
                         phase >= 5 ? (space + j) % 3 : space;
        unsigned live = phase != 2 && !(phase == 6 && (j & 1)) &&
                        !(phase == 7 && j % 3 == 1);
        unsigned flight = phase != 3;
        unsigned elicit = flight && phase != 4;
        unsigned size = 1 + (1199 + 17 * j + 31 * phase) % 1452;
        /* Unoccupied slots deliberately look like packets to retire. */
        if (j >= count) {
            which = space;
            live = flight = elicit = 1;
        }
        rec[0] = j;
        rec[1] = 100 + j;
        rec[2] = size | ((word)which << 16) |
                 ((word)(live * LIVE + flight * FLIGHT + elicit * ELICIT) << 24);
        if (j < count && live) {
            if (flight) conn[2224 / 8] += size;
            if (elicit) ++conn[(344 + 496 * which + 488) / 8];
            if (which != space) {
                if (first_live == count) first_live = j;
                if (flight) remaining += size;
            }
        }
    }
    for (unsigned i = 0; i < WORDS; ++i) actual[i] = expected[i];

    /* Reconstruct the survivors and recompute the flight total from scratch. */
    for (unsigned j = 0; j < count; ++j) {
        volatile word *info = ring + ((head + j) % cap) * 16 + 2;
        if (((*info >> 16) & 255) == space) *info &= ~(1ULL << 24);
    }
    conn[2224 / 8] = remaining;
    conn[(344 + 496 * space + 488) / 8] = 0;
    if (cap) conn[2208 / 8] = (head + first_live) % cap;
    conn[2216 / 8] = count - first_live;
    if (quic_drop_space_records((word *)(actual + GUARD), request + 1)) return 1;
    if (request[0] != 37 || request[1] != CONN || request[2] != space ||
        request[3] != 83) return 2;
    for (unsigned i = 0; i < WORDS; ++i)
        if (actual[i] != expected[i]) return 3;
    return 0;
}

int run(void)
{
    unsigned cases = 0;
    for (unsigned i = 0; i < 5; ++i) {
        unsigned cap = (1U << i) - 1;
        for (unsigned h = 0; h < (cap ? cap : 1); ++h)
            for (unsigned n = 0; n <= cap; ++n)
                for (unsigned s = 0; s < 3; ++s)
                    for (unsigned p = 0; p < 8; ++p) {
                        int status = one(cap, h, n, s, p);
                        if (status) return status;
                        ++cases;
                    }
    }
    return cases == 7464 ? 0 : 4;
}
#ifdef __APPLE__
int main(void) { return run(); }
#endif

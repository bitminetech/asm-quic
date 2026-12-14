/* Check both the immediate return and the inherited return via the timer. */
typedef unsigned long long word;
typedef unsigned __int128 wide;
extern word quic_conn_close(word *, const word *, const word *, const word *);
extern word quic_conn_drain(word *, const word *, const word *);

enum {
    STATE = 1, FLAGS = 9, ERROR = 10, REASON = 11, DELAY = 0x830 / 8,
    SMOOTH = 0x8e0 / 8, VARIANCE = 0x8e8 / 8, COUNT = 0x8f8 / 8,
    LOSS = 0x900 / 8, CLOSE = 0x920 / 8, PING = 0x928 / 8, WORDS = 2520 / 8
};

static int check(int drain, word state, word reason, word flags, word now, word variance) {
    word memory[WORDS + 2], expected[WORDS + 2];
    word *slot = memory + 1, *want = expected + 1;
    word input[] = {now, 0x60a, 11};
    for (unsigned i = 0; i < WORDS + 2; ++i)
        memory[i] = 0xaa55bb66cc77dd88ULL ^ i;
    slot[STATE] = state;
    slot[REASON] = reason;
    slot[FLAGS] = flags;
    slot[DELAY] = 25000;
    slot[SMOOTH] = 333000;
    slot[VARIANCE] = variance;
    for (unsigned i = 0; i < WORDS + 2; ++i)
        expected[i] = memory[i];
    if (state < (drain ? 4ULL : 3ULL)) {
        want[STATE] = drain ? 4 : 3;
        want[FLAGS] = drain ? (flags | 4) & ~512ULL : flags | 516;
        if (state < 3) want[ERROR] = input[1];
        if (!drain && !reason) want[REASON] = input[2];
        wide delta = (wide)4 * variance;
        wide deadline = now + 3 * (333000 + (delta < 1000 ? 1000 : delta) + 25000);
        want[COUNT] = 0;
        want[LOSS] = want[PING] = ~0ULL;
        want[CLOSE] = deadline < ~0ULL ? (word)deadline : ~1ULL;
    }
    word status = drain ? quic_conn_drain(slot, input, input + 1) :
                          quic_conn_close(slot, input, input + 1, input + 2);
    if (status || input[0] != now || input[1] != 0x60a || input[2] != 11) return 1;
    for (unsigned i = 0; i < WORDS + 2; ++i)
        if (memory[i] != expected[i]) return 2;
    return 0;
}

int run(void) {
    static const word values[] = {0, 1, 249, 250, 251, 1ULL << 62, ~0ULL};
    for (unsigned i = 0; i < 2; ++i)
        for (word state = 0; state <= 5; ++state)
            for (unsigned mask = 0; mask < 8; ++mask)
                for (unsigned j = 0; j < sizeof(values) / sizeof(values[0]); ++j) {
                    int rc = check(i, state, mask & 1, mask & 2 ? ~0ULL : 0,
                                   mask & 4 ? ~0ULL - 1 : 17, values[j]);
                    if (rc) return 2 * i + rc;
                }
    return 0;
}

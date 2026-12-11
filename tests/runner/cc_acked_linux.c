/* Independent integer-byte interpretation of RFC 9002 §7.8 and Appendix B.5. */
typedef unsigned long long u64;
extern u64 quic_cc_acked(u64 *, const u64 *, const u64 *, const u64 *);

static int check(u64 window, u64 threshold, u64 recovery, u64 sent, u64 bytes, u64 flag, unsigned size_slot, unsigned flag_slot)
{
    u64 canary = 0xa5a5a5a5a5a5a5a5ULL;
    u64 args[] = {canary, sent, bytes, flag, canary};
    u64 state[] = {canary, window, threshold, recovery, canary};
    u64 result = window, status = 0, packet_size = args[size_slot];
    if (!args[flag_slot] && sent > recovery) {
        u64 increase = packet_size;
        if (window >= threshold) {
            if (!window || packet_size > ~0ULL / 1200)
                status = 2;
            else
                increase = 1200 * packet_size / window;
        }
        if (!status) {
            if (increase > ~0ULL - window)
                status = 2;
            else
                result = window + increase;
        }
    }
    if (quic_cc_acked(state + 1, args + 1, args + size_slot, args + flag_slot) != status) return 1;
    if (state[0] != canary || state[1] != result || state[2] != threshold ||
        state[3] != recovery || state[4] != canary) return 2;
    if (args[0] != canary || args[1] != sent || args[2] != bytes || args[3] != flag || args[4] != canary) return 3;
    return 0;
}

static u64 random_word(u64 *state)
{
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    return *state;
}

int run(void)
{
    const u64 max = ~0ULL;
    const u64 product_limit = max / 1200;
    const u64 cases[][5] = {
        {0, 0, 10, 9, max}, {0, 0, 10, 10, max},
        {0, 0, 10, 11, 1}, {0, 1, 10, 11, 1290},
        {2400, 2401, 10, 11, 1200}, {2400, 2400, 10, 11, 1200},
        {2401, 2400, 10, 11, 1200}, {2401, 2400, 10, 11, 0},
        {max - 1, max, 10, 11, 1}, {max - 1, max, 10, 11, 2},
        {max / 2, max, 10, 11, max / 2},
        {max, max, 10, 11, 1200}, {1, 1, 10, 11, product_limit},
        {1, 1, 10, 11, product_limit + 1}, {2, 1, 10, 11, product_limit},
        {max / 2, max / 2, 10, 11, product_limit},
        {12000, 8000, max >> 1, (max >> 1) + 1, 65535},
        {12000, 8000, (max >> 1) + 1, max >> 1, 65535},
    };
    for (unsigned i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        const u64 *v = cases[i];
        const u64 flags[] = {0, 1, 2, 1ULL << 63, max};
        for (unsigned f = 0; f < sizeof(flags) / sizeof(flags[0]); ++f) {
            if (check(v[0], v[1], v[2], v[3], v[4], flags[f], 2, 3)) return 10 + i;
            if (check(v[0], v[1], v[2], v[3], v[4], flags[f], 1, 3)) return 50 + i;
        }
        if (check(v[0], v[1], v[2], v[3], v[4], 0, 2, 2)) return 80 + i;
        if (check(v[0], v[1], v[2], v[3], v[4], 0, 1, 1)) return 110 + i;
    }
    u64 seed = 0xe94e37a8a2a6ad23ULL;
    for (unsigned i = 0; i < 30000; ++i) {
        u64 window = random_word(&seed) >> (i % 64);
        u64 threshold = random_word(&seed) >> (i % 64);
        u64 sent = random_word(&seed);
        u64 recovery = random_word(&seed);
        u64 size = random_word(&seed) >> (i % 64);
        u64 flag = i % 3 == 0 ? 0 : (i % 3 == 1 ? 1 : random_word(&seed));
        if (check(window, threshold, recovery, sent, size, flag, 2, 3)) return 140;
    }
    return 0;
}

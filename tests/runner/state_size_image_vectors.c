/* Freestanding Linux runner for the linked quic_state_size implementation. */
typedef unsigned long long word;
extern word quic_state_size(const word *, word *);

static int check(word *config) {
    word before[24], out[] = {0xabc, ~0ULL, 0xdef};
    for (int i = 0; i < 24; ++i) before[i] = config[i];
    const word heap = before[9], t = 1ULL << 40, limit = 1ULL << 60;
    int valid = before[0] >= 192 && before[1] == 1 &&
        (before[2] == 1 || before[2] == 2) &&
        before[7] > 0 && before[7] < 65536 &&
        before[8] > 0 && before[8] <= (1ULL << 20) &&
        heap >= 65536 && heap <= t && (heap & (heap - 1)) == 0 &&
        before[10] < t && before[11] > 0 && before[11] < t && before[12] < t &&
        before[13] < limit && before[14] < limit && before[15] < limit &&
        before[16] != 0 && before[17] <= 1 &&
        before[18] >= 16 && before[18] <= 65536 && before[23] < (1ULL << 23);
    word size = ((1480 + 2520 * before[7] + 352 * before[8] + 63) & ~63ULL) + heap;
    if (quic_state_size(config, &out[1]) != (valid ? 0 : 6)) return 1;
    if (out[1] != (valid ? size : ~0ULL)) return 2;
    if (out[0] != 0xabc || out[2] != 0xdef) return 3;
    for (int i = 0; i < 24; ++i) if (before[i] != config[i]) return 4;
    return 0;
}

int run(void) {
    static const word edges[] = {0, 1, 2, 3, 15, 16, 17, 191, 192, 193, 65535, 65536,
        65537, (1ULL << 20) - 1, 1ULL << 20, (1ULL << 20) + 1,
        (1ULL << 23) - 1, 1ULL << 23, (1ULL << 40) - 1, 1ULL << 40,
        (1ULL << 40) + 1, (1ULL << 60) - 1, 1ULL << 60, ~0ULL};
    word c[24];
    for (word seed = 0; seed < 64; ++seed) {
        for (int i = 0; i < 24; ++i) c[i] = seed * 0x100000001ULL + i;
        c[0] = 192 + seed;
        c[1] = 1;
        c[2] = 1 + (seed & 1);
        c[7] = seed == 63 ? 65535 : 1 + seed;
        c[8] = seed == 63 ? 1048576 : 1 + seed * 41;
        c[9] = 65536ULL << (seed % 25);
        c[17] = seed & 1;
        c[18] = 16 + seed;
        c[23] = seed;
        for (int i = 0; i < 24; ++i) {
            word old = c[i];
            for (word j = 0; j < sizeof(edges) / sizeof(edges[0]); ++j) {
                c[i] = edges[j];
                int rc = check(c);
                if (rc) return rc;
            }
            c[i] = old;
        }
    }
    return 0;
}

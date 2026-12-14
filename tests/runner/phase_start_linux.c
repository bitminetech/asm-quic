/* Independent saturated arithmetic for the key update deadline. */
typedef unsigned long long word;
typedef unsigned __int128 wide;
extern word quic_phase_start(word *, const word *);

enum {
    NEXT_PN = 0x540 / 8, UNTIL = 0x7d8 / 8, FIRST = 0x7e8 / 8,
    DELAY = 0x830 / 8, SMOOTH = 0x8e0 / 8, VARIANCE = 0x8e8 / 8,
    COUNT = 0x8f8 / 8, WORDS = 2520 / 8
};

int run(void) {
    static const word counts[] = {0, 1, 16, 17, 44, 54, 63, 64, ~0ULL};
    static const word values[] = {0, 1, 249, 250, 251, 1ULL << 62, ~0ULL};
    for (unsigned i = 0; i < sizeof(counts) / sizeof(counts[0]); ++i)
        for (unsigned j = 0; j < sizeof(values) / sizeof(values[0]); ++j)
            for (unsigned k = 0; k < 4; ++k) {
                word before[WORDS + 2], record[WORDS + 2];
                word *want = before + 1;
                for (unsigned n = 0; n < WORDS + 2; ++n)
                    before[n] = 0x93b2fd7112317711ULL + n;
                word now = (k & 1) ? ~1ULL : 12345;
                want[NEXT_PN] = values[j];
                want[COUNT] = counts[i];
                want[VARIANCE] = values[j];
                want[SMOOTH] = k & 2 ? ~0ULL : 333000;
                want[DELAY] = 25000;
                for (unsigned n = 0; n < WORDS + 2; ++n) record[n] = before[n];
                wide var = (wide)4 * want[VARIANCE];
                wide base = want[SMOOTH] + (var < 1000 ? 1000 : var) + want[DELAY];
                wide end = base > ~0ULL || counts[i] >= 63 ? ~0ULL :
                    now + 3 * (base << counts[i]);
                want[FIRST] = want[NEXT_PN];
                want[UNTIL] = end >= ~0ULL ? ~1ULL : (word)end;
                word clock = now;
                if (quic_phase_start(record + 1, &clock) || clock != now) return 1;
                for (unsigned n = 0; n < WORDS + 2; ++n)
                    if (before[n] != record[n]) return 2;
            }
    return 0;
}

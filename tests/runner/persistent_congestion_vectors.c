/* RFC 9002 sections 5.2 and 7.6, Appendix B.8. Test the entire byte frame. */
#include <stdint.h>

typedef uint64_t word;
typedef __uint128_t wide;
extern word quic_persistent_congestion(word *, const word *);

enum {
    DELAY = 0x830 / 8, WINDOW = 0x8b8 / 8, RECOVERY = 0x8c8 / 8,
    LATEST = 0x8d0 / 8, MINIMUM = 0x8d8 / 8, SMOOTH = 0x8e0 / 8,
    VARIANCE = 0x8e8 / 8, WORDS = 2520 / 8
};

static word frame[WORDS + 2], expected[WORDS + 2];

static int exercise(word smooth, word variance, word delay, word latest)
{
    wide spread = (wide)variance * 4;
    wide threshold = 3 * (smooth + (spread < 1000 ? 1000 : spread) + delay);
    word boundary = threshold > UINT64_MAX ? UINT64_MAX : (word)threshold;
    word spans[] = {0, 1, boundary - 1, boundary, boundary + 1, UINT64_MAX - 1, UINT64_MAX};
    for (unsigned k = 0; k < sizeof spans / sizeof spans[0]; ++k) {
        for (unsigned i = 0; i < WORDS + 2; ++i)
            frame[i] = (i + 1) * UINT64_C(0x9e3779b97f4a7c15) + k;
        word *c = frame + 1;
        c[DELAY] = delay;
        c[LATEST] = latest;
        c[SMOOTH] = smooth;
        c[VARIANCE] = variance;
        for (unsigned i = 0; i < WORDS + 2; ++i) expected[i] = frame[i];
        word span = spans[k];
        if (threshold < span) {
            expected[1 + WINDOW] = 2400;
            expected[1 + RECOVERY] = 0;
            expected[1 + MINIMUM] = latest;
        }
        if (quic_persistent_congestion(c, &span) || span != spans[k]) return 1;
        for (unsigned i = 0; i < WORDS + 2; ++i)
            if (frame[i] != expected[i]) return 2;
    }
    return 0;
}

int run(void)
{
    static const word points[] = {
        0, 1, 249, 250, 251, 1000, 25000, 333000, UINT64_MAX / 12,
        UINT64_MAX / 4, UINT64_MAX / 4 + 1, UINT64_MAX / 3 - 1000,
        UINT64_MAX / 3 - 999, UINT64_MAX / 2, UINT64_MAX / 2 + 1, UINT64_MAX
    };
    for (unsigned i = 0; i < 16; ++i)
        for (unsigned j = 0; j < 16; ++j)
            for (unsigned k = 0; k < 16; ++k) {
                int error = exercise(points[i], points[j], points[k], points[(i+j+k) % 16]);
                if (error) return error;
            }
    return 0;
}

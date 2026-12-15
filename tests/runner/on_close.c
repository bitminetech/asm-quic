/* Exercise CloseEvent dispatch, slot lookup, closing and repeated requests. */
#include <stdint.h>

typedef uint64_t word;
typedef unsigned __int128 wide;
extern word quic_on_close(const word *event, word *state);

enum {
    TABLE = 1480, STRIDE = 2520, CAP = 3, WORDS = (TABLE + STRIDE * CAP) / 8,
    STATE = 1, FLAGS = 9, ERROR = 10, REASON = 11, DELAY = 0x830 / 8,
    SMOOTH = 0x8e0 / 8, VARIANCE = 0x8e8 / 8, COUNT = 0x8f8 / 8,
    LOSS = 0x900 / 8, CLOSE = 0x920 / 8, PING = 0x928 / 8
};
static word state[WORDS], expected[WORDS];

int run(void)
{
    static const word values[] = {0, 1, 249, 250, 251, 1ULL << 62, UINT64_MAX};
    for (unsigned n = 0; n < 16384; ++n) {
        word index = n & 3;
        word count = (n >> 2) & 3;
        word generation = (n & 16) ? UINT32_MAX : 0;
        word handle = (generation << 32) | (n & 32 ? UINT32_MAX : index);
        word code = values[n % 7] & ((1ULL << 62) - 1);
        word event[] = {32, 7, handle, code};
        word now = n & 64 ? UINT64_MAX - 1 : 17;
        word variance = values[(n / 64) % 7];
        state[208 / 8] = now;
        state[912 / 8] = TABLE;
        state[920 / 8] = count;
        for (unsigned i = 0; i < CAP; ++i) {
            word *slot = state + (TABLE + i * STRIDE) / 8;
            slot[0] = (generation ^ ((n >> 7) & 1)) | (n & 256 ? 0 : 1ULL << 63);
            slot[STATE] = (n >> 9) & 7;
            slot[REASON] = n & 4096 ? 31 : 0;
            slot[FLAGS] = n & 8192 ? UINT64_MAX : 0;
            slot[DELAY] = 25000;
            slot[SMOOTH] = 333000;
            slot[VARIANCE] = variance;
            slot[COUNT] = 17;
            slot[LOSS] = slot[PING] = slot[CLOSE] = slot[ERROR] = i + 1;
        }
        for (unsigned i = 0; i < WORDS; ++i) expected[i] = state[i];
        if (index < count && !(n & (32 | 128 | 256))) {
            word *want = expected + (TABLE + index * STRIDE) / 8;
            if (want[STATE] < 3) {
                wide delta = (wide)4 * variance;
                wide deadline = now + 3 * (333000 + (delta < 1000 ? 1000 : delta) + 25000);
                want[STATE] = 3;
                want[FLAGS] |= 1024 | 516;
                want[ERROR] = code;
                if (!want[REASON]) want[REASON] = 1;
                want[COUNT] = 0;
                want[LOSS] = want[PING] = UINT64_MAX;
                want[CLOSE] = deadline < UINT64_MAX ? (word)deadline : UINT64_MAX - 1;
            }
        }
        for (unsigned repeat = 0; repeat < 2; ++repeat) {
            if (quic_on_close(event, state)) return 1;
            if (event[0] != 32 || event[1] != 7 || event[2] != handle || event[3] != code) return 2;
            for (unsigned i = 0; i < WORDS; ++i)
                if (state[i] != expected[i]) return 3;
        }
    }
    return 0;
}

/* StreamCloseEvent, borrowed state and the stream table in include/state.inc. */
#include <stdint.h>

typedef uint64_t word;
#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif
extern word CORE quic_on_stream_close(const word *event, word *state);

enum { TABLE = 1480, STRIDE = 352, CAP = 4, WORDS = (TABLE + STRIDE * CAP) / 8 };
static word state[WORDS], before[WORDS];

int run(void)
{
    const word masks[] = {0, 16, UINT64_MAX, UINT64_MAX - 16};
    const word ids[] = {0, 1, 2, 3, 4, 0x80000000, 0xffffffff};
    const word live[] = {0, 1, 0x80000000};
    const word gen[] = {0, 1, 0x80000000, 0xffffffff};
    for (word n = 0; n <= CAP; ++n)
        for (word g = 0; g < 4; ++g)
            for (word l = 0; l < 3; ++l)
                for (word m = 0; m < 4; ++m) {
                    state[928 / 8] = TABLE;
                    state[936 / 8] = n;
                    for (word i = 0; i < CAP; ++i) {
                        word j = (TABLE + i * STRIDE) / 8;
                        state[j] = gen[(i + g) % 4] | (live[l] << 32);
                        state[j + 6] = masks[m];
                    }
                    for (word i = 0; i < WORDS; ++i) before[i] = state[i];
                    for (word h = 0; h < 4; ++h)
                        for (word k = 0; k < 7; ++k) {
                            word index = ids[k], key = (gen[h] << 32) | index;
                            word event[] = {24, 5, key};
                            int hit = index < n && live[l] && (index + g) % 4 == h;
                            word flags = (TABLE + index * STRIDE + 48) / 8;
                            for (int repeat = 0; repeat < 2; ++repeat) {
                                if (quic_on_stream_close(event, state) ||
                                    event[0] != 24 || event[1] != 5 || event[2] != key) return 1;
                                for (word i = 0; i < WORDS; ++i)
                                    if (state[i] != (before[i] | (hit && flags == i ? 16 : 0))) return 2;
                            }
                            if (hit) state[flags] = before[flags];
                        }
                }
    return 0;
}

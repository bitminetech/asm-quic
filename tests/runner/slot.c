/* Lookup vectors from docs/reference/node.md and include/state.inc. */
#include <stdint.h>
typedef uint64_t word;
#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif
extern word CORE quic_slot(const word *, const word *, const word *, const word *, const word *, word *);

extern word CORE quic_conn(const word *, const word *, word *);
extern word CORE quic_stream(const word *, const word *, word *);

static int table_cases(word field, word stride, word offset)
{
    static word state[1536];
    const word guard = UINT64_C(0xddddffffa5a50ff0);
    const word generations[] = {0, 1, 0x80000000, 0xffffffff};
    const word indices[] = {0, 1, 2, 3, 4, 0x80000000, 0xffffffff};
    word *table = &state[field / 8];
    *table = offset;
    for (word n = 0; n <= 4; ++n) {
        table[1] = n;
        for (unsigned g = 0; g < 4; ++g) {
            for (word live = 0; live < 3; ++live) {
                word flag = live == 2 ? 0x80000000 : live;
                for (word i = 0; i < n; ++i)
                    state[(offset + i * stride) / 8] = (flag << 32) | generations[(g + i) % 4];
                for (unsigned h = 0; h < 4; ++h) {
                    for (unsigned k = 0; k < 7; ++k) {
                        word i = indices[k], id = (generations[h] << 32) | i;
                        word expected = i < n && flag && h == (g + i) % 4 ? offset + i * stride : 0;
                        word output[] = {guard, ~expected, guard};
                        word before = stride;
                        if (quic_slot(table, table + 1, &stride, &id, state, output + 1) ||
                            output[1] != expected || output[0] != guard || output[2] != guard ||
                            id != ((generations[h] << 32) | i) || *table != offset || table[1] != n ||
                            stride != before) return 1;
                        output[1] = ~expected;
                        word status = field == 912 ? quic_conn(state, &id, output + 1)
                                                   : quic_stream(state, &id, output + 1);
                        if (status || output[1] != expected || output[0] != guard || output[2] != guard ||
                            id != ((generations[h] << 32) | i) || *table != offset || table[1] != n)
                            return 3;
                        for (word j = 0; j < n; ++j)
                            if (state[(offset + j * stride) / 8] !=
                                ((flag << 32) | generations[(g + j) % 4])) return 2;
                    }
                }
            }
        }
    }
    return 0;
}

int run(void)
{
    return table_cases(912, 2520, 1480) || table_cases(928, 352, 4000);
}

int main(void) { return run(); }

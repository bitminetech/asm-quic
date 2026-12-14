/* Exercise the nested handle call across the entire stream index range. */
typedef unsigned long long word;
extern word quic_stream_handle(const word *, const word *, word *);

enum { count = 1 << 20, table = 4000, stride = 352, heap = table + stride * count };
static word state[heap/8 + 32];
static const word generations[] = {0, 1, 65535, 1ULL << 31, 0xffffffffULL};

int run(void)
{
    state[0] = sizeof state;
    state[1] = 1;
    state[912/8] = 1480;
    state[920/8] = 1;
    state[928/8] = table;
    state[936/8] = count;
    state[944/8] = heap;
    state[952/8] = sizeof state - heap;
    state[1480/8] = (1ULL << 32) | 7;
    for (word i = 0; i < count; ++i) {
        word *s = state + (table + i * stride)/8;
        s[2] = 7;
        for (unsigned k = 0; k < sizeof generations / sizeof generations[0]; ++k) {
            word g = generations[k];
            word result[] = {0x11223344, ~((g << 32) | i), 0x55667788};
            s[0] = (1ULL << 32) | g;
            if (quic_stream_handle(state, s, result + 1)) return 1;
            if (result[1] != ((g << 32) | i)) return 2;
            if (result[0] != 0x11223344 || result[2] != 0x55667788) return 3;
            if (s[0] != ((1ULL << 32) | g) || state[928/8] != table) return 4;
        }
    }
    return 0;
}

typedef unsigned char byte;
typedef unsigned long long word;
struct sample {
    word role;
    byte client[32], server[32], hp[16], keys[48];
};
#include "next_rx_keys.h"

extern word invoke_next_rx_keys(byte *);
static byte arena[2112] __attribute__((aligned(16)));
static byte expected[sizeof arena];

static void put(byte *p, word n) {
    for (unsigned i = 0; i < 8; ++i) p[i] = (byte)(n >> (8 * i));
}

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        for (unsigned pass = 0; pass < 16; ++pass) {
            unsigned conn = 16 + 8 * pass;
            for (unsigned i = 0; i < sizeof arena; ++i)
                arena[i] = (byte)(13 * i + k + 119 * pass);
            put(arena + conn + 16, v->role);
            for (unsigned i = 0; i < 32; ++i) {
                arena[conn + 1832 + i] = v->client[i];
                arena[conn + 1864 + i] = v->server[i];
            }
            for (unsigned i = 0; i < 16; ++i) arena[conn + 1640 + i] = v->hp[i];
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            for (unsigned i = 0; i < 48; ++i) expected[conn + 1896 + i] = v->keys[i];
            word end = invoke_next_rx_keys(arena + conn);
#if defined(__x86_64__)
            word low = 0;
            for (unsigned i = 0; i < 8; ++i) low |= (word)v->hp[i] << (8 * i);
            if (end != low) return 1;
#else
            if (end != (word)(arena + conn + 1944)) return 1;
#endif
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != expected[i]) return 2;
        }
    }
    return 0;
}

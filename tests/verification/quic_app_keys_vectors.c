typedef unsigned char byte;
typedef unsigned long long word;
struct sample {
    unsigned length, seed, role;
    word flags, installed;
    byte master[32], digest[32], client[32], server[32], keys[96], next_rx[48];
};
#include "app_keys.h"

extern word invoke_app_keys(byte *, byte *);
static byte arena[10496] __attribute__((aligned(16)));
static byte expected[sizeof arena];

static void put(byte *p, word n) {
    for (unsigned i = 0; i < 8; ++i) p[i] = (byte)(n >> (8 * i));
}

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        for (unsigned pass = 0; pass < 16; ++pass) {
            unsigned conn = (pass & 8 ? 8256 : 16) + 8 * (pass & 7);
            unsigned tls = (pass & 8 ? 16 : 2080) + 8 * ((pass * 3) & 7);
            for (unsigned i = 0; i < sizeof arena; ++i)
                arena[i] = (byte)(13 * i + k + 119 * pass);
            put(arena + conn + 16, v->role);
            put(arena + conn + 1336, v->flags);
            put(arena + tls + 704, 7464);
            put(arena + tls + 712, 24);
            put(arena + tls + 720, v->length);
            for (unsigned i = 0; i < v->length; ++i)
                arena[tls + 728 + i] = (byte)(37 * i + i / 7 + v->seed);
            for (unsigned i = 0; i < 32; ++i) arena[tls + 184 + i] = v->master[i];
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            put(expected + conn + 1336, v->installed);
            for (unsigned i = 0; i < 32; ++i) {
                expected[tls + 616 + i] = v->digest[i];
                expected[conn + 1832 + i] = v->client[i];
                expected[conn + 1864 + i] = v->server[i];
            }
            for (unsigned i = 0; i < 96; ++i) expected[conn + 1608 + i] = v->keys[i];
            for (unsigned i = 0; i < 48; ++i) expected[conn + 1896 + i] = v->next_rx[i];
            word end = invoke_app_keys(arena + conn, arena + tls);
#if defined(__x86_64__)
            word low = 0;
            for (unsigned i = 0; i < 8; ++i) low |= (word)v->keys[32 + i] << (8 * i);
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

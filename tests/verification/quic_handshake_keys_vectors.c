typedef unsigned char byte;
typedef unsigned long long word;
struct sample {
    unsigned length, seed, role;
    word flags, installed;
    byte shared[32], secret[32], digest[32], client[32], server[32], keys[96], master[32];
};
#include "handshake_keys.h"

extern word invoke_handshake_keys(byte *, byte *);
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
            put(arena + conn + 840, v->flags);
            put(arena + tls + 704, 7464);
            put(arena + tls + 712, 24);
            put(arena + tls + 720, v->length);
            for (unsigned i = 0; i < v->length; ++i)
                arena[tls + 728 + i] = (byte)(37 * i + i / 7 + v->seed);
            for (unsigned i = 0; i < 32; ++i) arena[tls + 56 + i] = v->shared[i];
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            put(expected + conn + 840, v->installed);
            for (unsigned i = 0; i < 32; ++i) {
                expected[tls + 88 + i] = v->secret[i];
                expected[tls + 184 + i] = v->master[i];
                expected[tls + 616 + i] = v->digest[i];
                expected[tls + 120 + i] = v->client[i];
                expected[tls + 152 + i] = v->server[i];
            }
            for (unsigned i = 0; i < 96; ++i) expected[conn + 1112 + i] = v->keys[i];
            word end = invoke_handshake_keys(arena + conn, arena + tls);
            if (end != 0) return 1;
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != expected[i]) return 2;
        }
    }
    return 0;
}

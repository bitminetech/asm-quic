typedef unsigned char byte;
typedef unsigned long long word;
struct sample {
    unsigned space, role, offset;
    word flags, after;
    byte client[32], server[32], keys[96];
};
#include "install_keys.h"

extern byte *invoke_install_keys(word, const byte *, const byte *, byte *);
static byte arena[2112] __attribute__((aligned(16)));
static byte expected[sizeof arena];

static void put(byte *p, word n) {
    for (unsigned i = 0; i < 8; ++i) p[i] = (byte)(n >> (8 * i));
}

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        for (unsigned pass = 0; pass < 16; ++pass) {
            unsigned conn = 112 + 8 * (pass % 2);
            unsigned space = conn + v->offset;
            unsigned a = 16 + pass, b = 2000 + pass;
            unsigned client = pass < 8 ? a : b, server = pass < 8 ? b : a;
            if ((k / 6) % 8 == 0 && pass % 2 == 0) server = client;
            for (unsigned i = 0; i < sizeof arena; ++i)
                arena[i] = (byte)(13 * i + k + 119 * pass);
            put(arena + conn + 16, v->role);
            put(arena + space, v->flags);
            for (unsigned i = 0; i < 32; ++i) {
                arena[client + i] = v->client[i];
                arena[server + i] = v->server[i];
            }
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            put(expected + space, v->after);
            for (unsigned i = 0; i < 96; ++i) expected[space + 272 + i] = v->keys[i];
            byte *end = invoke_install_keys(v->space, arena + client, arena + server, arena + conn);
            if (end != arena + space + 368) return 1;
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != expected[i]) return 2;
        }
    }
    return 0;
}

typedef unsigned char byte;
typedef unsigned long long word;
struct sample {
    unsigned length, role;
    word flags, installed;
    byte dcid[20], result[96];
};
#include "initial_install.h"

extern void invoke_initial_install(byte *, const byte *);
static byte arena[1024] __attribute__((aligned(16)));
static byte expected[sizeof arena];

static void put(byte *dst, word value) {
    for (unsigned i = 0; i < 8; ++i) dst[i] = (byte)(value >> (8 * i));
}

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        for (unsigned pass = 0; pass < 8; ++pass) {
            unsigned c = 64 + 8 * pass;
            unsigned in = c + (pass & 1 ? 104 : 232);
            if (pass >= 4) in = pass & 1 ? 16 : 960;
            for (unsigned i = 0; i < sizeof arena; ++i)
                arena[i] = (byte)(13 * i + k + 119 * pass);
            put(arena + c + 16, v->role);
            put(arena + c + 344, v->flags);
            put(arena + in, v->length);
            for (unsigned i = 0; i < v->length; ++i) arena[in + 8 + i] = v->dcid[i];
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            put(expected + c + 344, v->installed);
            for (unsigned i = 0; i < 96; ++i) expected[c + 616 + i] = v->result[i];
            invoke_initial_install(arena + c, arena + in);
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != expected[i]) return 1;
        }
    }
    return 0;
}

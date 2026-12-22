typedef unsigned char byte;
struct sample { byte key[32], entropy[32], digest[32]; };
#include "reseed.h"

extern void invoke_reseed(void *, const void *);
static byte arena[512] __attribute__((aligned(16)));
static byte expected[sizeof arena];

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        for (unsigned pass = 0; pass < 2; ++pass) {
            unsigned base = 16 + pass * 8;
            unsigned input = 400 - pass * 8;
            for (unsigned i = 0; i < sizeof arena; ++i)
                arena[i] = (byte)(13 * i + k + 119 * pass);
            for (unsigned i = 0; i < 32; ++i) {
                arena[base + 224 + i] = v->key[i];
                arena[input + i] = v->entropy[i];
            }
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            for (unsigned i = 0; i < 32; ++i) expected[base + 224 + i] = v->digest[i];
            invoke_reseed(arena + base, arena + input);
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != expected[i]) return 2;
        }
    }
    return 0;
}

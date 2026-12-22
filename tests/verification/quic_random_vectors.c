typedef unsigned char byte;
struct sample { unsigned n; byte key[32], count[8], next[8], output[257]; };
#include "random.h"

extern void invoke_random(void *, void *, unsigned long long);
static byte arena[768] __attribute__((aligned(16)));
static byte expected[sizeof arena];

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        for (unsigned pass = 0; pass < 8; ++pass) {
            unsigned base = 16 + (pass % 2) * 8;
            unsigned dst = 384 + pass;
            for (unsigned i = 0; i < sizeof arena; ++i)
                arena[i] = (byte)(13 * i + k + 119 * pass);
            for (unsigned i = 0; i < 32; ++i) arena[base + 224 + i] = v->key[i];
            for (unsigned i = 0; i < 8; ++i) arena[base + 256 + i] = v->count[i];
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            for (unsigned i = 0; i < v->n; ++i) expected[dst + i] = v->output[i];
            for (unsigned i = 0; i < 8; ++i) expected[base + 256 + i] = v->next[i];
            invoke_random(arena + base, arena + dst, v->n);
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != expected[i]) return 2;
        }
    }
    return 0;
}

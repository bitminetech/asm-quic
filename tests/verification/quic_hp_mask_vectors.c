typedef unsigned char byte;
typedef unsigned long long word;
struct sample { byte key[16], sample[16], mask[16]; };
#include "hp_mask.h"

extern word quic_hp_mask(const byte *, const byte *, byte *);

static int test(const struct sample *v, unsigned k, unsigned s, unsigned m, unsigned seed) {
    _Alignas(64) byte memory[256], expected[256];
    for (unsigned i = 0; i < sizeof(memory); ++i)
        memory[i] = (byte)(i * 73u + seed);
    for (unsigned i = 0; i < 16; ++i) memory[k+i] = v->key[i];
    for (unsigned i = 0; i < 16; ++i) memory[s+i] = v->sample[i];
    for (unsigned i = 0; i < 16; ++i)
        if (memory[k+i] != v->key[i]) return 1;
    for (unsigned i = 0; i < sizeof(memory); ++i) expected[i] = memory[i];
    for (unsigned i = 0; i < 16; ++i) expected[m+i] = v->mask[i];
    if (quic_hp_mask(memory+k, memory+s, memory+m) != 0) return 2;
    for (unsigned i = 0; i < sizeof(memory); ++i)
        if (memory[i] != expected[i]) return 3;
    return 0;
}

int run(void) {
    for (unsigned n = 0; n < sizeof(vectors) / sizeof(*vectors); ++n) {
        for (unsigned j = 0; j < 8; ++j) {
            const struct sample *v = &vectors[n];
            unsigned k = 16 + 8*j;
            int code = test(v, k, 112 + 8*((j+3)%8), 176 + 8*((j+5)%8), n+j);
            if (code) return code;
            // The generated records after the first three use consecutive
            // 16-byte windows from a common stream, at offsets 0, 8, 16, 24.
            unsigned s = n < 3 ? k+16 : k+8*((n-3)%4);
            code = test(v, k, s, 128+8*j, 255-n-j);
            if (code) return code;
        }
    }
    return 0;
}

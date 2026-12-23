typedef unsigned char byte;
typedef unsigned long long word;
struct sample { word offset, total, status; byte key[16], input[64], output[64], scratch[32]; };
#include "unprotect.h"

extern word quic_unprotect(const byte *, byte *, word, word, byte *);

static int test(const struct sample *v, unsigned layout, unsigned seed) {
    _Alignas(64) byte memory[3840], expected[3840];
    unsigned k = 16 + 8 * layout;
    unsigned p = 152 + layout;
    unsigned w = 256 + 8 * ((layout + 3) % 8);
    for (unsigned i = 0; i < sizeof(memory); ++i)
        memory[i] = (byte)(i * 73u + seed);
    for (unsigned i = 0; i < 16; ++i) memory[k+32+i] = v->key[i];
    for (unsigned i = 0; i < 64; ++i) memory[p+i] = v->input[i];
    for (unsigned i = 0; i < sizeof(memory); ++i) expected[i] = memory[i];
    for (unsigned i = 0; i < 64; ++i) expected[p+i] = v->output[i];
    if (!v->status)
        for (unsigned i = 0; i < 32; ++i) expected[w+3368+i] = v->scratch[i];
    if (quic_unprotect(memory+k, memory+p, v->offset, v->total, memory+w) != v->status) return 1;
    for (unsigned i = 0; i < sizeof(memory); ++i)
        if (memory[i] != expected[i]) return i < w ? 2 : 3;
    return 0;
}

int run(void) {
    for (unsigned n = 0; n < sizeof(vectors) / sizeof(*vectors); ++n) {
        for (unsigned j = 0; j < 8; ++j) {
            int code = test(&vectors[n], j, n+j);
            if (code) return code;
        }
    }
    return 0;
}

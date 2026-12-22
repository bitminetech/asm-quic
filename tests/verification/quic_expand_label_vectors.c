typedef unsigned char byte;
struct sample {
    unsigned label_size, context_size, length;
    byte secret[32], label[32], context[32], result[64];
};
#include "expand_label.h"

#ifndef __x86_64__
#define expand quic_expand_label
#endif
extern byte *expand(const byte *, const byte *, unsigned long, const byte *,
                    unsigned long, unsigned long, byte *);
static byte area[256] __attribute__((aligned(16)));
static byte expected[sizeof area];

int run(void) {
    for (unsigned t = 0; t < sizeof vectors / sizeof vectors[0]; ++t) {
        const struct sample *v = vectors + t;
        for (unsigned k = 0; k < 16; ++k) {
            unsigned secret = 8 + k % 8;
            unsigned label = 56 + (k * 3) % 8;
            unsigned context = 104 + (k * 5) % 8;
            unsigned out = k < 8 ? 160 + k : k < 11 ? secret : k < 14 ? label : context;
            for (unsigned j = 0; j < sizeof area; ++j)
                expected[j] = area[j] = (byte)(19 * t + k + j * 47);
            for (unsigned j = 0; j < 32; ++j)
                expected[secret + j] = area[secret + j] = v->secret[j];
            for (unsigned j = 0; j < v->label_size; ++j)
                expected[label + j] = area[label + j] = v->label[j];
            for (unsigned j = 0; j < v->context_size; ++j)
                expected[context + j] = area[context + j] = v->context[j];
            for (unsigned j = 0; j < v->length; ++j)
                expected[out + j] = v->result[j];

            const byte *l = v->label_size || k % 2 ? area + label : 0;
            const byte *c = v->context_size || k % 2 ? area + context : 0;
            byte *dst = v->length || k % 2 ? area + out : 0;
            byte *end = expand(area + secret, l, v->label_size, c, v->context_size, v->length, dst);
            if (end != (dst ? dst + v->length : 0)) return 1;
            for (unsigned j = 0; j < sizeof area; ++j)
                if (area[j] != expected[j]) return 2;
        }
    }
    return 0;
}

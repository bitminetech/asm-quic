typedef unsigned char byte;
struct sample {
    unsigned length;
    byte dcid[20], result[96];
};
#include "initial_derive.h"

extern void quic_initial_derive(byte *, const byte *);
static byte arena[256] __attribute__((aligned(16)));
static byte expected[sizeof arena];

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        for (unsigned pass = 0; pass < 8; ++pass) {
            unsigned in = (pass < 4 ? 16 : 176) + 8 * (pass % 4);
            unsigned out = (pass < 4 ? 96 : 16) + 8 * ((pass / 2) % 2);
            for (unsigned i = 0; i < sizeof arena; ++i)
                arena[i] = (byte)(13 * i + k + 119 * pass);
            for (unsigned i = 0; i < 8; ++i) arena[in + i] = i ? 0 : (byte)v->length;
            for (unsigned i = 0; i < v->length; ++i) arena[in + 8 + i] = v->dcid[i];
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            for (unsigned i = 0; i < 96; ++i) expected[out + i] = v->result[i];
            quic_initial_derive(arena + out, arena + in);
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != expected[i]) return 1;
        }
    }
    return 0;
}

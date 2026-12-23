typedef unsigned char byte;
struct sample {
    unsigned long long length;
    unsigned status;
    byte dcid[20], result[96];
};
#include "initial_keys.h"

extern unsigned long long quic_initial_keys(const byte *, byte *);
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
            for (unsigned i = 0; i < 8; ++i) arena[in + i] = (byte)(v->length >> (8 * i));
            for (unsigned i = 0; i < 20 && i < v->length; ++i) arena[in + 8 + i] = v->dcid[i];
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            if (!v->status)
                for (unsigned i = 0; i < 96; ++i) expected[out + i] = v->result[i];
            if (quic_initial_keys(arena + in, arena + out) != v->status) return 2;
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != expected[i]) return 1;
        }
    }
    return 0;
}

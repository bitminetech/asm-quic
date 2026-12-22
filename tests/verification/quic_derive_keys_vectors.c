typedef unsigned char byte;
struct sample {
    byte secret[32], result[48];
};
#include "derive_keys.h"

extern byte *quic_derive_keys(const byte *, byte *);
static byte arena[192] __attribute__((aligned(16)));
static byte expected[sizeof arena];

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        for (unsigned pass = 0; pass < 32; ++pass) {
            unsigned secret = pass < 16 ? 16 + pass : 112 + pass % 16;
            unsigned out = pass < 16 ? 96 + 4 * (pass % 4) : 16 + 4 * (pass % 4);
            for (unsigned i = 0; i < sizeof arena; ++i)
                arena[i] = (byte)(13 * i + k + 119 * pass);
            for (unsigned i = 0; i < 32; ++i) arena[secret + i] = v->secret[i];
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            for (unsigned i = 0; i < 48; ++i) expected[out + i] = v->result[i];
            byte *end = quic_derive_keys(arena + secret, arena + out);
            if (end != arena + out + 48) return 1;
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != expected[i]) return 2;
        }
    }
    return 0;
}

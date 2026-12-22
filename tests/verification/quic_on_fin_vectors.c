typedef unsigned char byte;
typedef unsigned long long word;
struct sample {
    unsigned length, seed;
    byte secret[32], valid[32], invalid[32];
    unsigned status[6];
};
#include "on_fin.h"

extern word invoke_on_fin(byte *, byte *, byte *, byte *);
static byte arena[8448] __attribute__((aligned(16)));
static byte expected[sizeof arena];

static void put64(byte *p, word x) {
    for (unsigned i = 0; i < 8; ++i) p[i] = (byte)(x >> (8 * i));
}

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        const unsigned lengths[6] = {32, 32, 0, 31, 33, 64};
        for (unsigned pass = 0; pass < 8; ++pass) {
            unsigned base = 16 + (pass % 2) * 8;
            byte *tls = arena + base;
            byte *secret = pass < 4 ? tls + 120 + 32 * (pass % 2) : arena + 8200;
            byte *wire = arena + 8288 + pass;
            for (unsigned variant = 0; variant < 6; ++variant) {
                for (unsigned i = 0; i < sizeof arena; ++i)
                    arena[i] = (byte)(13 * i + k + 119 * pass + 71 * variant);
                put64(tls + 704, 7464);
                put64(tls + 712, 24);
                put64(tls + 720, v->length);
                for (unsigned i = 0; i < v->length; ++i)
                    tls[728 + i] = (byte)(37 * i + i / 7 + v->seed);
                for (unsigned i = 0; i < 32; ++i) {
                    secret[i] = v->secret[i];
                    wire[i] = variant == 1 ? v->invalid[i] : v->valid[i];
                    wire[32 + i] = variant == 5 ? v->valid[i] : 0;
                }
                for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
                if (invoke_on_fin(wire, wire + lengths[variant], secret, tls) != v->status[variant])
                    return 1 + variant;
                for (unsigned i = 0; i < sizeof arena; ++i)
                    if (arena[i] != expected[i]) return 10 + variant;
            }
        }
    }
    return 0;
}

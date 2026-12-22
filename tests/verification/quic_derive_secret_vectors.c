typedef unsigned char byte;
typedef unsigned long long word;
struct sample {
    unsigned length, seed, label_length;
    byte secret[32], label[32], digest[32], result[32];
};
#include "derive_secret.h"

extern byte *invoke_derive_secret(const byte *, const byte *, word, byte *, byte *);
static byte arena[8448] __attribute__((aligned(16)));
static byte expected[sizeof arena];

static void put64(byte *p, word x) {
    for (unsigned i = 0; i < 8; ++i) p[i] = (byte)(x >> (8 * i));
}

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        for (unsigned pass = 0; pass < 16; ++pass) {
            unsigned base = 16 + (pass % 2) * 8;
            byte *tls = arena + base;
            unsigned secret = pass < 2 ? base + 88 : pass < 4 ? base + 184 : 8200 + pass % 8;
            unsigned label = 8256 + (3 * pass) % 8;
            unsigned out = pass < 2 ? base + 120 + 32 * pass :
                           pass < 4 ? 8352 + 32 * (pass - 2) :
                           pass < 12 ? 8336 + pass % 8 : pass < 14 ? secret : label;
            for (unsigned i = 0; i < sizeof arena; ++i)
                arena[i] = (byte)(13 * i + k + 119 * pass);
            put64(tls + 704, 7464);
            put64(tls + 712, 24);
            put64(tls + 720, v->length);
            for (unsigned i = 0; i < v->length; ++i)
                tls[728 + i] = (byte)(37 * i + i / 7 + v->seed);
            for (unsigned i = 0; i < 32; ++i) arena[secret + i] = v->secret[i];
            for (unsigned i = 0; i < v->label_length; ++i) arena[label + i] = v->label[i];
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            for (unsigned i = 0; i < 32; ++i) {
                expected[base + 616 + i] = v->digest[i];
                expected[out + i] = v->result[i];
            }
            const byte *l = v->label_length || pass % 2 ? arena + label : 0;
            byte *end = invoke_derive_secret(arena + secret, l, v->label_length, arena + out, tls);
            if (end != arena + out + 32) return 1;
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != expected[i]) return 2;
        }
    }
    return 0;
}

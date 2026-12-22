typedef unsigned char byte;
typedef unsigned long long word;
struct sample { unsigned length, seed; byte replacement[36]; };
#include "message_hash.h"

extern void invoke_message_hash(void *);
static byte arena[8240] __attribute__((aligned(16)));
static byte expected[sizeof arena];

static void put64(byte *p, word x) {
    for (unsigned i = 0; i < 8; ++i) p[i] = (byte)(x >> (8 * i));
}

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        for (unsigned pass = 0; pass < 2; ++pass) {
            unsigned base = 16 + pass * 8;
            byte *tls = arena + base;
            for (unsigned i = 0; i < sizeof arena; ++i)
                arena[i] = (byte)(13 * i + k + 119 * pass);
            put64(tls + 704, 7464);
            put64(tls + 712, 24);
            put64(tls + 720, v->length);
            for (unsigned i = 0; i < v->length; ++i)
                tls[728 + i] = (byte)(37 * i + i / 7 + v->seed);
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            for (unsigned i = 0; i < 32; ++i) expected[base + 616 + i] = v->replacement[4 + i];
            put64(expected + base + 720, 36);
            for (unsigned i = 0; i < 36; ++i) expected[base + 728 + i] = v->replacement[i];
            invoke_message_hash(tls);
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != expected[i]) return 2;
        }
    }
    return 0;
}

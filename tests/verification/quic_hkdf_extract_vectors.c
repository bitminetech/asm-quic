typedef unsigned char byte;
struct sample {
    unsigned mode;
    byte salt[32], ikm[32], result[32];
};
#include "hkdf_extract.h"

extern unsigned long quic_hkdf_extract(const byte *, const byte *, byte *);
static byte area[192] __attribute__((aligned(16)));
static byte expected[sizeof area];

int run(void) {
    for (unsigned t = 0; t < sizeof vectors / sizeof vectors[0]; ++t) {
        const struct sample *v = vectors + t;
        for (unsigned k = 0; k < 80; ++k) {
            unsigned salt = 8 + k % 8;
            unsigned ikm = 72 + (k / 8) % 8;
            /* Both inputs are staged before output. The handshake's master
               secret call reuses salt as the 32-byte destination. */
            unsigned output = k < 64 ? 136 + 8 * (k % 2) : k < 72 ? 8 : 72;
            if (k >= 72) ikm = 72 + k % 8;
            for (unsigned j = 0; j < sizeof area; ++j)
                expected[j] = area[j] = (byte)(19 * t + k + j * 47);
            for (unsigned j = 0; j < 32; ++j) {
                expected[salt + j] = area[salt + j] = v->salt[j];
                expected[ikm + j] = area[ikm + j] = v->ikm[j];
            }
            for (unsigned j = 0; j < 32; ++j)
                expected[output + j] = v->result[j];
            if (quic_hkdf_extract((v->mode & 1) ? area + salt : 0,
                                  (v->mode & 2) ? area + ikm : 0, area + output)) return 1;
            for (unsigned j = 0; j < sizeof area; ++j)
                if (area[j] != expected[j]) return 2;
        }
    }
    return 0;
}

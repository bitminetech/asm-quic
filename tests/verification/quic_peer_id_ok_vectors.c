typedef unsigned char byte;
struct sample { unsigned n, m, result; byte host[128], expected[48]; };
#include "peer_id_ok.h"

extern unsigned long long invoke_peer_id_ok(const void *);
static byte arena[768] __attribute__((aligned(16)));
static byte saved[sizeof arena];

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        for (unsigned pass = 0; pass < 2; ++pass) {
            byte *tls = arena + 16 + 8 * pass;
            for (unsigned i = 0; i < sizeof arena; ++i)
                arena[i] = (byte)(13 * i + k + 119 * pass);
            for (unsigned i = 0; i < 8; ++i) {
                tls[312 + i] = i ? 0 : (byte)v->n;
                tls[648 + i] = i ? 0 : (byte)v->m;
            }
            for (unsigned i = 0; i < v->n; ++i) tls[320 + i] = v->host[i];
            for (unsigned i = 0; i < v->m; ++i) tls[656 + i] = v->expected[i];
            for (unsigned i = 0; i < sizeof arena; ++i) saved[i] = arena[i];
            if (invoke_peer_id_ok(tls) != v->result) return 1;
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != saved[i]) return 2;
        }
    }
    return 0;
}

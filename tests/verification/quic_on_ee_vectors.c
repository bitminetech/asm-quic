/* The Lean generator supplies inputs, statuses and committed fields.
 * Compare the entire connection prefix including padding and guards. */
typedef unsigned long long u64;
typedef unsigned char byte;
struct vector {
    unsigned server, retried, size;
    byte wire[96];
    unsigned prior_token;
    u64 prior_max;
    unsigned status;
    u64 limits[10];
    unsigned has_token;
    byte token[16];
};
#include "on_ee.h"
_Static_assert(sizeof cases / sizeof *cases == 652, "incomplete Lean records");
extern u64 read_params(const byte *, const byte *, u64 *, byte *);
static _Alignas(16) byte scratch[8064];
static u64 region[268], expected[268];

static int check(const struct vector *v) {
    u64 *c = region + 1, *e = expected + 1;
    for (unsigned i = 0; i < 268; ++i) region[i] = 0xa5a5a5a5a5a5a5a5ULL;
    c[16/8] = v->server;
    c[72/8] = 512 | (v->retried * 2048) | (v->prior_token * 65536);
    c[232/8] = 3;
    c[240/8] = 0x030201;
    c[264/8] = 2;
    c[272/8] = 0x0b0a;
    c[296/8] = 1;
    c[304/8] = 20;
    for (unsigned i = 0; i < 9; ++i) c[2040/8 + i] = 101 + i;
    c[2112/8] = v->prior_max;
    for (unsigned i = 0; i < 268; ++i) expected[i] = region[i];
    for (unsigned i = 0; i < 10; ++i) e[2040/8 + i] = v->limits[i];
    if (v->has_token) {
        e[72/8] |= 65536;
        for (unsigned i = 0; i < 16; ++i) ((byte *)e)[144 + i] = v->token[i];
    }
    for (unsigned i = 0; i < sizeof scratch; ++i) scratch[i] = 0x5a;
    if (read_params(v->wire, v->wire + v->size, c, scratch) != v->status) return 1;
    /* Only the nine ALPN bytes at SC_TLS may change outside the connection. */
    for (unsigned i = 0; i < sizeof scratch; ++i)
        if ((i < 8024 || i >= 8033) && scratch[i] != 0x5a) return 4;
    for (unsigned i = 0; i < 268; ++i)
        if (region[i] != expected[i]) return v->status ? 2 : 3;
    return 0;
}

int run(void) {
    for (unsigned i = 0; i < sizeof cases / sizeof *cases; ++i) {
        int rc = check(cases + i);
        if (rc) return rc;
    }
    return 0;
}

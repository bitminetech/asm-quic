/* The key share is identified by its offset inside state. Compare the
 * entire connection and TLS prefixes, message, guards and scratch bounds. */
typedef unsigned long long u64;
typedef unsigned char byte;
struct vector {
    unsigned sent, size;
    byte wire[4080];
    unsigned status, group, offset, length;
    u64 limits[10];
};
#include "on_client_hello.h"
_Static_assert(sizeof cases / sizeof *cases == 592, "incomplete Lean records");
extern u64 read_hello(const byte *, const byte *, u64 *, byte *, u64 *, u64 *);
static _Alignas(16) byte scratch[12160];
static _Alignas(16) u64 state[2048], expected[2048];

static int check(const struct vector *v) {
    u64 *c = state + 1, *tls = state + 320;
    u64 *e = expected + 1, *et = expected + 320;
    byte *input = (byte *)(state + 1536);
    for (unsigned i = 0; i < 2048; ++i) state[i] = 0xa5a5a5a5a5a5a5a5ULL;
    state[0] = sizeof state;
    c[16/8] = 1;
    c[72/8] = 512;
    c[264/8] = 2;
    c[272/8] = 0x0b0a;
    for (unsigned i = 0; i < 9; ++i) c[2040/8 + i] = 101 + i;
    c[2112/8] = 77;
    tls[16/8] = v->sent;
    for (unsigned i = 0; i < v->size; ++i) input[i] = v->wire[i];
    for (unsigned i = 0; i < 2048; ++i) expected[i] = state[i];
    for (unsigned i = 0; i < 10; ++i) e[2040/8 + i] = v->limits[i];
    if (!v->status) {
        et[8/8] = v->group;
        et[632/8] = v->length ? 12288 + v->offset : 0;
        et[640/8] = v->length;
    }
    for (unsigned i = 0; i < sizeof scratch; ++i) scratch[i] = 0x5a;
    u64 code = read_hello(input, input + v->size, c, scratch, tls, state);
    if (code != v->status) return 1;
    for (unsigned i = 0; i < sizeof scratch; ++i)
        if ((i < 8024 || i >= 8024 + 4096) && scratch[i] != 0x5a) return 4;
    for (unsigned i = 0; i < 2048; ++i)
        if (state[i] != expected[i]) return i < 320 ? (code ? 2 : 3) : (code ? 5 : 6);
    return 0;
}

int run(void) {
    for (unsigned i = 0; i < sizeof cases / sizeof *cases; ++i) {
        int rc = check(cases + i);
        if (rc) return rc;
    }
    return 0;
}

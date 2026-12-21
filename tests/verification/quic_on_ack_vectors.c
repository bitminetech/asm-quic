typedef unsigned long long u64;

struct field { u64 offset, before, after; };
struct vector {
    u64 request[4], ranges[6], count;
    struct field data[96];
};

#include "on_ack.h"
_Static_assert(sizeof cases / sizeof *cases == 2304, "incomplete Lean records");
extern u64 quic_on_ack(u64 *, const u64 *, const u64 *);

enum { SIZE = 12288 };
static _Alignas(16) u64 arena[SIZE/8], expected[SIZE/8];

static int check(const struct vector *v, u64 fill) {
    u64 request[4], ranges[6];
    for (unsigned i = 0; i < 4; ++i) request[i] = v->request[i];
    for (unsigned i = 0; i < 6; ++i) ranges[i] = v->ranges[i];
    for (unsigned i = 0; i < SIZE/8; ++i) arena[i] = expected[i] = 0;
    for (unsigned i = 0; i < 64; ++i) arena[968/8+i] = expected[968/8+i] = ~0ULL;
    for (unsigned i = 0; i < 32; ++i)
        arena[512/8+i] = expected[512/8+i] = fill + i;
    arena[(1480+24)/8] = expected[(1480+24)/8] = fill;
    for (unsigned i = 0; i < v->count; ++i) {
        const struct field *f = v->data+i;
        if (f->offset % 8 || f->offset >= SIZE) return 1;
        arena[f->offset/8] = f->before;
        expected[f->offset/8] = f->after;
    }
    if (quic_on_ack(arena, request, ranges)) return 2;
    for (unsigned i = 0; i < 4; ++i) if (request[i] != v->request[i]) return 3;
    for (unsigned i = 0; i < 6; ++i) if (ranges[i] != v->ranges[i]) return 4;
    for (unsigned i = 0; i < SIZE/8; ++i)
        if (arena[i] != expected[i]) return 5;
    return 0;
}

int run(void) {
    for (unsigned i = 0; i < sizeof cases / sizeof *cases; ++i) {
        int err = check(cases+i, 0x12345678ULL);
        if (err) return err;
        err = check(cases+i, 0xfedcba9876543210ULL);
        if (err) return err + 10;
    }
    return 0;
}

typedef unsigned long long u64;
typedef unsigned char byte;

struct vector {
    u64 mode, seed, old, extent, reserve, n, second, start, next, flags, id, tag;
    u64 code, acked, final, maximum, window, count, flags_after, done, limit, told;
    u64 conn_flags, conn_done, conn_limit, peer_done, peer_max, freed, released;
    u64 head, offset, len;
    byte actions[512], data[216];
};

#include "stream_tell.h"
_Static_assert(sizeof cases / sizeof *cases == 2200, "incomplete Lean records");
extern u64 quic_stream_tell(u64 *, const u64 *, u64 *, u64 *);

enum { CONN = 1480, STREAM = 4000, HEAP = 8192, SIZE = HEAP + 512 };
static _Alignas(16) u64 arena[SIZE/8], expected[SIZE/8];
static _Alignas(16) u64 output[96], actions[96];

static void segment(unsigned pos, u64 start, u64 len, u64 link, u64 seed) {
    u64 *r = arena + (HEAP + 256*pos + 16)/8;
    r[0] = link;
    r[1] = start;
    r[2] = len;
    for (unsigned i = 0; i < len; ++i)
        ((byte *)(r+3))[i] = (byte)(seed + 71*pos + 37*i);
}

static int check(const struct vector *v, byte fill) {
    u64 args[] = {CONN, STREAM, v->reserve};
    u64 result[] = {0x123456789ULL, ~0ULL, 0xabcdeffedULL};
    for (unsigned i = 0; i < SIZE; i++) ((byte *)arena)[i] = fill;
    for (unsigned i = 0; i < sizeof output; i++) ((byte *)output)[i] = fill;
    output[0] = v->extent;
    output[1] = 24;
    output[2] = v->old;
    for (unsigned i = 0; i < v->old; i += 24) {
        output[3+i/8] = 24;
        output[4+i/8] = 2;
        output[5+i/8] = i;
    }
    arena[0] = SIZE;
    arena[120/8] = 1024;
    arena[128/8] = 512;
    arena[136/8] = v->window;
    arena[912/8] = CONN;
    arena[920/8] = 1;
    arena[928/8] = STREAM;
    arena[936/8] = 1;
    arena[944/8] = HEAP;
    arena[952/8] = arena[960/8] = 512;
    for (unsigned i = 0; i < 64; ++i) arena[968/8+i] = ~0ULL;
    arena[HEAP/8] = arena[(HEAP+256)/8] = 8;
    if (v->n) segment(0, v->start, v->n, v->second ? HEAP+272 : 0, v->seed);
    if (v->second) segment(1, v->next, v->second, 0, v->seed);
    u64 *c = arena + CONN/8;
    u64 *s = arena + STREAM/8;
    c[0] = 0x176543210ULL;
    c[72/8] = 1;
    c[2128/8] = 320;
    c[2144/8] = 47;
    c[2168/8] = v->maximum;
    c[2176/8] = 4;
    c[2184/8] = 0;
    s[0] = 0x1fedcba98ULL;
    s[8/8] = 0;
    s[16/8] = 0x76543210;
    s[24/8] = ~0ULL;
    s[32/8] = v->id;
    s[40/8] = v->tag;
    s[48/8] = v->flags;
    s[56/8] = v->code;
    s[72/8] = 0;
    s[112/8] = v->acked;
    s[304/8] = v->n ? HEAP+16 : 0;
    s[312/8] = 11;
    s[328/8] = v->final;
    s[336/8] = 256;
    s[344/8] = 3;
    for (unsigned i = 0; i < SIZE/8; ++i) expected[i] = arena[i];
    for (unsigned i = 0; i < 96; ++i) actions[i] = output[i];
    actions[2] = v->count;
    for (unsigned i = 0; i < v->count-v->old; ++i)
        ((byte *)actions)[24+v->old+i] = v->actions[i];

    c = expected + CONN/8;
    s = expected + STREAM/8;
    c[72/8] = v->conn_flags;
    c[2128/8] = v->conn_limit;
    c[2144/8] = v->conn_done;
    c[2168/8] = v->peer_max;
    c[2176/8] = v->peer_done;
    s[48/8] = v->flags_after;
    s[304/8] = v->head;
    s[312/8] = v->done;
    s[336/8] = v->limit;
    s[344/8] = v->told;
    if (v->head) {
        u64 *r = expected + v->head/8;
        r[1] = v->offset;
        r[2] = v->len;
        for (unsigned i = 0; i < v->len; ++i) ((byte *)(r+3))[i] = v->data[i];
    }
    if (v->released) {
        /* The two allocated buddies coalesce on the second release. */
        u64 order = v->released == 1 ? 8 : 9;
        expected[960/8] -= v->released*256;
        expected[968/8 + order] = 0;
        expected[HEAP/8] = order | (1ULL << 32);
        expected[HEAP/8+1] = expected[HEAP/8+2] = ~0ULL;
    }
    if (v->freed) {
        s[0] = 0xfedcba98;
        c[2184/8] = ~0ULL;
    }
    if (quic_stream_tell(arena, args, output, result+1) != 0) return 1;
    if (result[1] != v->freed || result[0] != 0x123456789ULL || result[2] != 0xabcdeffedULL) return 2;
    if (args[0] != CONN || args[1] != STREAM || args[2] != v->reserve) return 3;
    for (unsigned i = 0; i < 96; ++i) if (actions[i] != output[i]) return 4;
    for (unsigned i = 0; i < SIZE/8; ++i) if (arena[i] != expected[i]) return 5;
    return 0;
}

int run(void) {
    for (unsigned i = 0; i < sizeof cases / sizeof *cases; ++i) {
        int rc = check(cases+i, 0x5a);
        if (rc) return rc;
        rc = check(cases+i, 0xc3);
        if (rc) return rc;
    }
    return 0;
}

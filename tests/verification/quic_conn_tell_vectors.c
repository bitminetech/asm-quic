typedef unsigned long long u64;
typedef unsigned char byte;

struct slot {
    u64 index, id, flags, final, acked, flags_after, consumed, limit, told;
    u64 freed, head, offset, len, released;
    byte data[13];
};

struct vector {
    u64 seed, old, extent, reserve, phase, role, flags, key_len, slots;
    u64 count, flags_after, consumed, limit, peer_done, peer_max;
    struct slot chain[3];
    byte actions[512];
};

#include "conn_tell.h"
_Static_assert(sizeof cases / sizeof *cases == 3072, "incomplete Lean records");
extern u64 quic_conn_tell(u64 *, const u64 *, const u64 *, u64 *);

enum { CONN = 1480, STREAM = 4000, HEAP = 8192, SIZE = HEAP + 512 };
static _Alignas(16) u64 arena[SIZE/8], expected[SIZE/8];
static _Alignas(16) u64 output[96], actions[96];

static void pattern(u64 *dst, unsigned len, u64 seed) {
    for (unsigned i = 0; i < len; ++i) ((byte *)dst)[i] = (byte)(seed + 37*i);
}

static int check(const struct vector *v, byte fill) {
    u64 offset = CONN, reserve = v->reserve;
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
    arena[136/8] = 32;
    arena[912/8] = CONN;
    arena[920/8] = 1;
    arena[928/8] = STREAM;
    arena[936/8] = v->slots;
    arena[944/8] = HEAP;
    arena[952/8] = arena[960/8] = 512;
    for (unsigned i = 0; i < 64; ++i) arena[968/8+i] = ~0ULL;
    arena[HEAP/8] = arena[(HEAP+256)/8] = 8;
    u64 *c = arena + CONN/8;
    c[0] = 0x176543210ULL;
    c[1] = v->phase;
    c[2] = v->role;
    c[3] = (1ULL << 63) + v->seed;
    c[4] = 0x100000011ULL;
    pattern(c+5, 32, v->seed+19);
    c[72/8] = v->flags;
    c[80/8] = (1ULL << 40) + v->seed;
    c[88/8] = 3;
    c[2128/8] = 320;
    c[2144/8] = 47;
    c[2168/8] = 32;
    c[2176/8] = 4;
    c[2184/8] = v->slots ? v->chain[0].index : ~0ULL;
    c[2384/8] = v->key_len;
    pattern(c+2392/8, v->key_len, v->seed+97);

    for (unsigned i = 0; i < v->slots; ++i) {
        const struct slot *x = v->chain+i;
        u64 *s = arena + (STREAM + x->index * 352)/8;
        s[0] = 0x1abc00000ULL + x->index;
        s[1] = 0;
        s[2] = 0x76543210;
        s[3] = i+1 == v->slots ? ~0ULL : v->chain[i+1].index;
        s[4] = x->id;
        s[5] = v->seed+x->index;
        s[6] = x->flags;
        s[7] = 0x100000000ULL + v->seed+x->index;
        s[72/8] = 0;
        s[112/8] = x->acked;
        s[304/8] = x->index == 0 ? HEAP+16 : 0;
        s[312/8] = 11;
        s[328/8] = x->final;
        s[336/8] = 256;
        s[344/8] = 3;
        if (!x->index) {
            u64 *r = arena + (HEAP+16)/8;
            r[0] = 0;
            r[1] = 11;
            r[2] = 13;
            pattern(r+3, 13, v->seed);
        }
    }
    for (unsigned i = 0; i < SIZE/8; ++i) expected[i] = arena[i];
    for (unsigned i = 0; i < 96; ++i) actions[i] = output[i];
    actions[2] = v->count;
    for (unsigned i = 0; i < v->count-v->old; ++i)
        ((byte *)actions)[24+v->old+i] = v->actions[i];

    c = expected + CONN/8;
    c[72/8] = v->flags_after;
    c[2128/8] = v->limit;
    c[2144/8] = v->consumed;
    c[2168/8] = v->peer_max;
    c[2176/8] = v->peer_done;
    u64 *link = c+2184/8;
    for (unsigned i = 0; i < v->slots; ++i) {
        const struct slot *x = v->chain+i;
        u64 *s = expected + (STREAM + x->index * 352)/8;
        s[48/8] = x->flags_after;
        s[304/8] = x->head;
        s[312/8] = x->consumed;
        s[336/8] = x->limit;
        s[344/8] = x->told;
        if (x->head) {
            u64 *r = expected + x->head/8;
            r[1] = x->offset;
            r[2] = x->len;
            for (unsigned j = 0; j < x->len; ++j) ((byte *)(r+3))[j] = x->data[j];
        }
        if (x->released) {
            expected[960/8] -= 256;
            expected[968/8 + 8] = 0;
            expected[HEAP/8] = 8 | (1ULL << 32);
            expected[HEAP/8+1] = expected[HEAP/8+2] = ~0ULL;
        }
        if (x->freed) {
            s[0] &= 0xffffffff;
            *link = s[3];
        } else link = s+3;
    }
    if (quic_conn_tell(arena, &offset, &reserve, output) != 0) return 1;
    if (offset != CONN || reserve != v->reserve) return 2;
    for (unsigned i = 0; i < 96; ++i) if (actions[i] != output[i]) return 3;
    for (unsigned i = 0; i < SIZE/8; ++i) if (arena[i] != expected[i]) return 4;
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

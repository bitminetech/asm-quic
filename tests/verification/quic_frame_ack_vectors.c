typedef unsigned long long u64;
typedef unsigned char u8;

struct field { u64 offset, before, after; };
struct vector {
    u64 request[5], next, error, delay, count;
    const u64 *ranges;
    const u8 *wire;
    u64 fields;
    struct field data[112];
};

#include "frame_ack.h"
_Static_assert(sizeof cases / sizeof *cases == 2304, "incomplete Lean records");
extern u64 quic_frame_ack(u64 *, const u64 *, const u8 *, u64 *, u64 *);

enum { SIZE = 12288, WORK = 12336, PACKET = 1776 };
static _Alignas(16) u64 arena[SIZE/8], expected[SIZE/8], scratch[WORK/8+4];
static _Alignas(16) u8 packet[PACKET], copy[PACKET];

static int check(const struct vector *v, u64 fill) {
    u64 request[5], result[4] = {fill, fill, fill, fill};
    for (unsigned i = 0; i < 5; ++i) request[i] = v->request[i];
    u64 first = request[3], stop = request[4];
    if (first > stop || stop > PACKET || stop-first > 1504 || v->count > 763 || v->fields > 112)
        return 1;
    for (unsigned i = 0; i < PACKET; ++i)
        packet[i] = copy[i] = i >= first && i < stop ? v->wire[i-first] : (u8)(fill+i);
    for (unsigned i = 0; i < WORK/8+4; ++i) scratch[i] = fill;
    u64 *work = scratch+2;
    work[0] = WORK;
    for (unsigned i = 0; i < SIZE/8; ++i) arena[i] = expected[i] = 0;
    for (unsigned i = 0; i < 64; ++i) arena[968/8+i] = expected[968/8+i] = ~0ULL;
    for (unsigned i = 0; i < 32; ++i)
        arena[512/8+i] = expected[512/8+i] = fill + i;
    arena[(1480+24)/8] = expected[(1480+24)/8] = fill;
    for (unsigned i = 0; i < v->fields; ++i) {
        const struct field *f = v->data+i;
        if (f->offset % 8 || f->offset >= SIZE) return 1;
        arena[f->offset/8] = f->before;
        expected[f->offset/8] = f->after;
    }
    if (quic_frame_ack(arena, request, packet, work, result+1)) return 2;
    for (unsigned i = 0; i < 5; ++i) if (request[i] != v->request[i]) return 3;
    for (unsigned i = 0; i < PACKET; ++i) if (packet[i] != copy[i]) return 4;
    for (unsigned i = 0; i < SIZE/8; ++i)
        if (arena[i] != expected[i]) return 5;
    if (result[1] != v->next || result[2] != v->error) return 6;
    if (v->count && work[88/8] != v->delay) return 7;
    for (unsigned i = 0; i < 2*v->count; ++i)
        if (work[128/8+i] != v->ranges[i]) return 8;
    if (work[0] != WORK || scratch[0] != fill || scratch[1] != fill ||
        work[WORK/8] != fill || work[WORK/8+1] != fill ||
        result[0] != fill || result[3] != fill) return 9;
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

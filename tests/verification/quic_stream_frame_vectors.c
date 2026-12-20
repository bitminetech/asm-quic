typedef unsigned long long u64;
typedef unsigned char byte;

struct vector {
    u64 id, offset, skip, room, n, fin, mode, status, used, advance;
    byte wire[1200], packet[160];
};
#include "stream_frame.h"
_Static_assert(sizeof cases / sizeof *cases == 1236, "incomplete Lean records");

extern u64 quic_stream_frame(const u64 *, const u64 *, const u64 *, u64 *, byte *, u64 *);

static _Alignas(16) u64 state[2048], saved[2048], packet[22], report[4];
static _Alignas(16) byte out[1232];

static int check(const struct vector *v, byte fill) {
    u64 *c = state + 16, *s = state + 512;
    u64 args[] = {v->offset, v->fin, v->n, 0x33445566, 128, v->mode == 7 ? 8 : 0,
                  v->room, v->skip};
    u64 original[8];
    for (unsigned i = 0; i < 8; ++i) original[i] = args[i];
    for (unsigned i = 0; i < sizeof state; ++i) ((byte *)state)[i] = (byte)(31*i + 17);
    state[0] = sizeof state;
    c[2200/8] = 4;
    c[2216/8] = v->mode == 4 ? 4 : 1;
    c[2224/8] = 100;
    c[2232/8] = v->mode >= 5 ? 100 : 1300;
    s[0] = 0x1234abcd;
    s[32/8] = v->id;
    s[72/8] = 8192;
    s[88/8] = v->offset;
    s[96/8] = v->offset + 1217;
    state[8192/8] = 9216;
    state[8192/8+1] = 17;
    state[9216/8] = v->mode == 1 ? 8192 : 0;
    state[9216/8+1] = v->mode == 2 ? 0 : 1200;
    for (unsigned i = 0; i < 2048; ++i) saved[i] = state[i];
    for (unsigned i = 0; i < 22; ++i) packet[i] = 0xa5a5a5a5a5a5a5a5ULL;
    packet[1+40/8] = v->mode == 6 ? 10 : 8;
    packet[1+48/8] = v->mode == 3 ? 6 : v->skip % 6;
    for (unsigned i = 0; i < 4; ++i) report[i] = fill;
    for (unsigned i = 0; i < sizeof out; ++i) out[i] = fill;
    u64 status = quic_stream_frame(state,s,args,packet+1,out+8,report+1);
    if (status != v->status) return 1;
    if (!status && (report[1] != v->used || report[2] != v->advance)) return 2;
    if (report[0] != fill || report[3] != fill) return 3;
    if (packet[0] != 0xa5a5a5a5a5a5a5a5ULL || packet[21] != packet[0]) return 4;
    for (unsigned i = 0; i < 160; ++i)
        if (((byte *)(packet+1))[i] != v->packet[i]) return 5;
    for (unsigned i = 0; i < sizeof out; ++i) {
        u64 start = 8 + v->skip;
        if (status && i >= start && i < start + v->room) continue;
        byte want = i >= start && i < start + v->advance ? v->wire[i-start] : fill;
        if (out[i] != want) return 6;
    }
    for (unsigned i = 0; i < 2048; ++i) if (state[i] != saved[i]) return 7;
    for (unsigned i = 0; i < 8; ++i) if (args[i] != original[i]) return 8;
    return 0;
}

int run(void) {
    for (unsigned i = 0; i < sizeof cases / sizeof *cases; ++i) {
        int rc = check(cases + i, 0x5a);
        if (rc) return rc;
        rc = check(cases + i, 0xc3);
        if (rc) return rc;
    }
    return 0;
}

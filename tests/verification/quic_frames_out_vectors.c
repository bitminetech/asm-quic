typedef unsigned long long u64;
typedef unsigned char byte;

struct vector {
    u64 space, room, mode, error, phase, flags, pending, streams;
    u64 sent, len, ranges, sf, hs, ap, ack_count, ack_at, used, cwnd, pf, refs;
    u64 flags_after, pending_after, charged, advance, sf_after, count_after, at_after, sent_after;
    u64 first_flags, first_sent;
    byte wire[1184], packet[160];
};
#include "frames_out.h"
_Static_assert(sizeof cases / sizeof *cases == 2448, "incomplete Lean records");

extern u64 quic_frames_out(u64 *, const u64 *, u64 *, byte *, u64 *);

static _Alignas(16) u64 state[2048], saved[2048], packet[22], report[3];
static _Alignas(16) byte out[1216];

static int check(const struct vector *v, byte fill) {
    u64 *c = state + 1480/8;
    u64 base = 1480 + 344 + 496*v->space;
    u64 *sp = state + base/8;
    u64 args[] = {1480, base, 1184-v->room};
    u64 original[3];
    for (unsigned i = 0; i < 3; ++i) original[i] = args[i];
    for (unsigned i = 0; i < sizeof state; ++i)
        ((byte *)state)[i] = (byte)(31*i + v->mode + 17);
    state[0] = sizeof state;
    state[208/8] = 5000;
    state[912/8] = 1480;
    state[920/8] = 1;
    state[928/8] = 4000;
    state[936/8] = 3;
    state[944/8] = 5056;
    c[8/8] = v->phase;
    c[72/8] = v->flags;
    c[80/8] = v->error;
    c[224/8] = v->pending ? 0x100000000ULL : ~0ULL;
    c[(344+496)/8] = v->hs;
    c[(344+992)/8] = v->ap;
    c[2112/8] = 6000;
    c[2120/8] = 4000;
    c[2128/8] = 0x40000000;
    c[2168/8] = 16383;
    c[2184/8] = v->streams ? 2 : ~0ULL;
    c[2200/8] = 4;
    c[2216/8] = v->used;
    c[2224/8] = 100;
    c[2232/8] = v->cwnd;
    c[2376/8] = 0x8070605040302010ULL + v->mode;
    sp[0] = v->sf;
    sp[32/8] = 3333;
    sp[40/8] = v->ack_count;
    sp[48/8] = v->ack_at;
    sp[72/8] = v->ranges;
    sp[80/8] = 16384;
    sp[88/8] = 16500;
    sp[96/8] = 4;
    sp[104/8] = 65;
    sp[368/8] = 6144;
    sp[376/8] = v->len;
    sp[384/8] = v->sent;
    u64 *s = state + 4704/8;
    s[0] = 0x1234abcd;
    s[24/8] = ~0ULL;
    s[32/8] = 64;
    s[48/8] = 16;
    s[64/8] = 0x4000;
    s[72/8] = 8704;
    s[88/8] = 0;
    s[96/8] = 11;
    s[104/8] = 0;
    s[120/8] = 100;
    ((byte *)s)[128] = 0;
    s[336/8] = 0x40000000;
    state[8704/8] = 0;
    state[8704/8+1] = 11;
    for (unsigned i = 0; i < 2048; ++i) saved[i] = state[i];
    saved[(1480+72)/8] = v->flags_after;
    saved[(1480+224)/8] = v->pending_after ? 0x100000000ULL : ~0ULL;
    saved[(1480+2120)/8] = v->charged;
    saved[(4704+48)/8] = v->first_flags;
    saved[(4704+104)/8] = v->first_sent;
    saved[base/8] = v->sf_after;
    saved[(base+40)/8] = v->count_after;
    saved[(base+48)/8] = v->at_after;
    saved[(base+384)/8] = v->sent_after;
    for (unsigned i = 0; i < 22; ++i) packet[i] = 0xa5a5a5a5a5a5a5a5ULL;
    packet[1+32/8] = v->space;
    packet[1+40/8] = v->pf;
    packet[1+48/8] = v->refs;
    for (unsigned i = 0; i < 3; ++i) report[i] = fill;
    for (unsigned i = 0; i < sizeof out; ++i) out[i] = fill;
    if (quic_frames_out(state,args,packet+1,out+8,report+1)) return 1;
    if (report[1] != v->advance || report[1] > v->room) return 2;
    if (report[0] != fill || report[2] != fill) return 3;
    if (packet[0] != 0xa5a5a5a5a5a5a5a5ULL || packet[21] != packet[0]) return 4;
    for (unsigned i = 0; i < 160; ++i)
        if (((byte *)(packet+1))[i] != v->packet[i]) return 5;
    for (unsigned i = 0; i < sizeof out; ++i) {
        u64 start = 8 + 1184 - v->room;
        if (i >= start && i < start + v->advance) {
            if (out[i] != v->wire[i-start]) return 6;
        } else if ((i < start || i >= 8 + 1184 || !v->streams || v->space != 2) && out[i] != fill)
            return 7;
    }
    for (unsigned i = 0; i < 2048; ++i) if (state[i] != saved[i]) return 8;
    for (unsigned i = 0; i < 3; ++i) if (args[i] != original[i]) return 9;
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

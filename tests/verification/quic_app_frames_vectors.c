typedef unsigned long long u64;
typedef unsigned char byte;

struct vector {
    u64 flags, skip, room, mode, sequence, pending;
    u64 flags_after, pending_after, charged, advance;
    u64 first_flags, first_sent, last_flags, last_sent;
    byte wire[1200], packet[160];
};
#include "app_frames.h"
_Static_assert(sizeof cases / sizeof *cases == 1808, "incomplete Lean records");

extern u64 quic_app_frames(u64 *, const u64 *, u64 *, byte *, u64 *);
extern u64 quic_ref_lost(u64 *, const u64 *);

static _Alignas(16) u64 state[2048], saved[2048], packet[22], report[3];
static _Alignas(16) byte out[1232];

static int check(const struct vector *v, byte fill) {
    u64 *c = state + 1480/8;
    u64 args[] = {1480, v->mode == 5 ? 8 : 0, v->room, v->skip};
    u64 original[4];
    for (unsigned i = 0; i < 4; ++i) original[i] = args[i];
    for (unsigned i = 0; i < sizeof state; ++i)
        ((byte *)state)[i] = (byte)(31*i + v->mode + 17);
    state[0] = sizeof state;
    state[912/8] = 1480;
    state[920/8] = 1;
    state[928/8] = 4000;
    state[936/8] = 3;
    state[944/8] = 5056;
    c[72/8] = v->flags;
    c[224/8] = v->pending ? v->sequence : ~0ULL;
    c[2112/8] = v->mode == 6 ? 4006 : v->mode == 7 ? 4016 : 6000;
    c[2120/8] = 4000;
    c[2128/8] = 0x40000000;
    c[2168/8] = 16383;
    c[2184/8] = v->mode == 0 ? ~0ULL : v->mode == 1 ? 1 : 2;
    c[2200/8] = 4;
    c[2216/8] = v->mode == 3 ? 4 : 1;
    c[2224/8] = 100;
    c[2232/8] = v->mode == 4 || v->mode == 5 ? 100 : 1300;
    c[2376/8] = 0x8070605040302010ULL + v->mode;
    for (unsigned i = 0; i < 3; ++i) {
        u64 *s = state + (4000 + 352*i)/8;
        s[0] = 0x1234abcd;
        s[24/8] = i == 0 || v->mode == 1 ? ~0ULL : i-1;
        s[32/8] = i == 1 ? ~0ULL : i == 2 ? 64 : 3;
        s[48/8] = v->mode == 8 && i == 2 ? 2576 : 16;
        s[64/8] = 0x4000;
        s[72/8] = 8192 + i*256;
        s[88/8] = 0;
        s[96/8] = i == 2 ? 11 : 19;
        s[104/8] = 0;
        s[120/8] = 100;
        ((byte *)s)[128] = 0;
        s[336/8] = 0x40000000;
        state[s[72/8]/8] = 0;
        state[s[72/8]/8+1] = s[96/8];
    }
    for (unsigned i = 0; i < 2048; ++i) saved[i] = state[i];
    saved[(1480+72)/8] = v->flags_after;
    saved[(1480+224)/8] = v->pending_after ? v->sequence : ~0ULL;
    saved[(1480+2120)/8] = v->charged;
    saved[(4704+48)/8] = v->first_flags;
    saved[(4704+104)/8] = v->first_sent;
    saved[(4000+48)/8] = v->last_flags;
    saved[(4000+104)/8] = v->last_sent;
    for (unsigned i = 0; i < 22; ++i) packet[i] = 0xa5a5a5a5a5a5a5a5ULL;
    packet[1+40/8] = 8;
    packet[1+48/8] = v->mode == 2 ? 6 : v->mode == 9 ? 5 : 0;
    for (unsigned i = 0; i < 3; ++i) report[i] = fill;
    for (unsigned i = 0; i < sizeof out; ++i) out[i] = fill;
    if (quic_app_frames(state,args,packet+1,out+8,report+1)) return 1;
    if (report[1] != v->advance || report[1] > v->room) return 2;
    if (report[0] != fill || report[2] != fill) return 3;
    if (packet[0] != 0xa5a5a5a5a5a5a5a5ULL || packet[21] != packet[0]) return 4;
    for (unsigned i = 0; i < 160; ++i)
        if (((byte *)(packet+1))[i] != v->packet[i]) return 5;
    for (unsigned i = 0; i < sizeof out; ++i) {
        u64 start = 8 + v->skip;
        byte want = i >= start && i < start + v->advance ? v->wire[i-start] : fill;
        if (out[i] != want) return 6;
    }
    for (unsigned i = 0; i < 2048; ++i) if (state[i] != saved[i]) return 7;
    for (unsigned i = 0; i < 4; ++i) if (args[i] != original[i]) return 8;

    /* Feed each emitted retirement back through the linked loss dispatcher. */
    if (v->pending && !v->pending_after) {
        u64 loss[] = {14000,1480,2};
        unsigned found = 0;
        for (unsigned i = 0; i < packet[1+48/8]; ++i) {
            const u64 *ref = packet + 1 + 64/8 + 2*i;
            if ((ref[0] & 255) != 9) continue;
            ++found;
            state[14000/8] = saved[14000/8] = ref[0];
            state[14000/8+1] = saved[14000/8+1] = ref[1];
            if (quic_ref_lost(state,loss)) return 9;
        }
        if (found != 1) return 10;
        saved[(1480+224)/8] = v->sequence;
        for (unsigned i = 0; i < 2048; ++i) if (state[i] != saved[i]) return 11;
    }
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

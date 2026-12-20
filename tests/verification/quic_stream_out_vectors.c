typedef unsigned long long u64;
typedef unsigned char byte;

struct vector {
    u64 id, flags, losses, sent, skip, room, mode, tx, conn;
    u64 flags_after, losses_after, sent_after, conn_after, advance;
    u64 before[8], after[8];
    byte wire[1200], packet[160];
};
#include "stream_out.h"
_Static_assert(sizeof cases / sizeof *cases == 1656, "incomplete Lean records");

extern u64 quic_stream_out(u64 *, const u64 *, u64 *, byte *, u64 *);

static _Alignas(16) u64 state[2048], saved[2048], packet[22], report[3];
static _Alignas(16) byte out[1232];

static int check(const struct vector *v, byte fill) {
    const u64 slot = 4000 + 352 * v->skip;
    u64 *c = state + 1480/8, *s = state + slot/8;
    u64 args[] = {slot, 1480, v->mode == 7 ? 8 : 0, v->room, v->skip};
    u64 original[5];
    for (unsigned i = 0; i < 5; ++i) original[i] = args[i];
    for (unsigned i = 0; i < sizeof state; ++i) ((byte *)state)[i] = (byte)(31*i + 17);
    state[0] = sizeof state;
    state[928/8] = 4000;
    c[2112/8] = v->conn;
    c[2120/8] = 4000;
    c[2200/8] = 4;
    c[2216/8] = v->mode == 4 ? 4 : 1;
    c[2224/8] = 100;
    c[2232/8] = v->mode >= 5 && v->mode <= 7 ? 100 : 1300;
    s[0] = 0x1234abcd;
    s[32/8] = v->id;
    s[48/8] = v->flags;
    s[64/8] = 0x4000;
    s[72/8] = 8192;
    s[88/8] = 0;
    s[96/8] = 1217;
    s[104/8] = v->sent;
    s[120/8] = v->tx;
    ((byte *)s)[128] = v->losses;
    for (unsigned i = 0; i < 8; ++i) s[136/8+i] = v->before[i];
    s[336/8] = 0x40000000;
    state[8192/8] = 9216;
    state[8192/8+1] = 17;
    state[9216/8] = v->mode == 1 ? 8192 : 0;
    state[9216/8+1] = v->mode == 2 ? 0 : 1200;
    for (unsigned i = 0; i < 2048; ++i) saved[i] = state[i];
    saved[(1480+2120)/8] = v->conn_after;
    saved[(slot+48)/8] = v->flags_after;
    saved[(slot+104)/8] = v->sent_after;
    ((byte *)saved)[slot+128] = v->losses_after;
    for (unsigned i = 0; i < 8; ++i) saved[(slot+136)/8+i] = v->after[i];
    for (unsigned i = 0; i < 22; ++i) packet[i] = 0xa5a5a5a5a5a5a5a5ULL;
    packet[1+40/8] = v->mode == 6 ? 10 : 8;
    packet[1+48/8] = v->mode == 3 ? 6 : v->skip % 6;
    for (unsigned i = 0; i < 3; ++i) report[i] = fill;
    for (unsigned i = 0; i < sizeof out; ++i) out[i] = fill;
    if (quic_stream_out(state,args,packet+1,out+8,report+1)) return 1;
    if (report[1] != v->advance || report[1] > v->room) return 2;
    if (report[0] != fill || report[2] != fill) return 3;
    if (packet[0] != 0xa5a5a5a5a5a5a5a5ULL || packet[21] != packet[0]) return 4;
    for (unsigned i = 0; i < 160; ++i)
        if (((byte *)(packet+1))[i] != v->packet[i]) return 5;
    for (unsigned i = 0; i < sizeof out; ++i) {
        u64 start = 8 + v->skip;
        /* A rejected queue may have left a provisional prefix after the committed bytes. */
        if ((v->mode == 1 || v->mode == 2) && i >= start + v->advance && i < start + v->room)
            continue;
        byte want = i >= start && i < start + v->advance ? v->wire[i-start] : fill;
        if (out[i] != want) return 6;
    }
    for (unsigned i = 0; i < 2048; ++i) if (state[i] != saved[i]) return 7;
    for (unsigned i = 0; i < 5; ++i) if (args[i] != original[i]) return 8;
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

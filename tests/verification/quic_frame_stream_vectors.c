#include "quic_stream_frame_fixture.h"

extern Word quic_frame_stream(Word *, const Word *, const Byte *, Word *);

static Word original[(HEAP+MAX)/8+1], wire[16], copy[16];

static unsigned put(Byte *p, Word v, unsigned tag) {
    unsigned width = 1u << tag;
    for (unsigned i = 0; i < width; ++i) p[width-i-1] = (Byte)(v >> (8*i));
    p[0] |= (Byte)(tag << 6);
    return width;
}

/* Compare parsing followed by reception with the verified receiver called
 * on the original fields. A truncated header must leave the state alone. */
static int check(unsigned type, unsigned begin, unsigned tags,
                 Word offset, Word len, unsigned count, int cut) {
    init(12,0);
    for (unsigned i = 0; i < sizeof(wire); ++i) ((Byte *)wire)[i] = (Byte)(19*i+17);
    Byte *packet = (Byte *)wire;
    unsigned at = begin;
    at += put(packet+at,1,tags&3);
    if (type&4) at += put(packet+at,offset,(tags>>2)&3);
    if (type&2) at += put(packet+at,len,(tags>>4)&3);
    if (cut >= (int)(at-begin)) return 0;
    unsigned end = cut < 0 ? at+count : begin+(unsigned)cut;
    Word req[] = { CONN,begin,end,type }, out[] = { 11,12,13,14 };
    for (unsigned i = 0; i < 16; ++i) copy[i] = wire[i];
    for (unsigned i = 0; i < sizeof(mem)/8; ++i) original[i] = mem[i];
    Word status = quic_frame_stream(mem,req,packet,out+1);
    if (out[0] != 11 || out[3] != 14 || req[0] != CONN || req[1] != begin ||
        req[2] != end || req[3] != type) return 1;
    for (unsigned i = 0; i < 16; ++i) if (wire[i] != copy[i]) return 2;
    Word n = type&2 ? len : count;
    if (cut >= 0 || n > count) {
        if (status != 2 || out[1] != 12 || out[2] != 13) return 3;
    } else {
        Word args[] = { CONN,1,type&4 ? offset : 0,n,at%8,type&1 };
        Word answer[] = { 99,99 };
        if (quic_on_stream_frame(original,args,packet+(at&~7u),answer)) return 4;
        if (status || out[1] != answer[0] || out[2] != at+n) return 5;
    }
    for (unsigned i = 0; i < sizeof(mem)/8; ++i) if (original[i] != mem[i]) return 6;
    return 0;
}

#define CHECK(expr) do { int result = (expr); if (result) return result; } while (0)

int run(void) {
    for (unsigned type = 8; type < 16; ++type) {
        for (unsigned tags = 0; tags < 64; ++tags) {
            if (!(type&4) && (tags&12)) continue;
            if (!(type&2) && (tags&48)) continue;
            for (unsigned begin = 0; begin < 8; ++begin) {
                CHECK(check(type,begin,tags,5,9,16,-1));
                CHECK(check(type,begin,tags,0,0,0,-1));
            }
            for (int cut = 0; cut < 24; ++cut)
                CHECK(check(type,3,tags,5,9,16,cut));
            if (type&2) CHECK(check(type,1,tags,5,17,16,-1));
        }
        if (type&2) CHECK(check(type,1,63,5,(1ULL<<62)-1,16,-1));
        if (type&4) CHECK(check(type,2,63,(1ULL<<62)-1,8,8,-1));
    }
    return 0;
}

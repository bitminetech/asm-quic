#include "quic_peer_stream_layout.h"

typedef unsigned long long Word;
typedef unsigned char Byte;

extern Word quic_on_stream_frame(Word *, const Word *, const Byte *, Word *);

enum { CONN = ST_FIXED, STREAM = CONN+C_SIZE, HEAD = (STREAM+304)/8,
       HEAP = (STREAM+S_SIZE+63)&~63, MAX = 4096, WIDTH = 192 };
static Word mem[(HEAP+MAX)/8+1], source[(WIDTH+8)/8];
static Byte seen[WIDTH], expected[WIDTH];
static Word origin;
static unsigned size;

static void init(unsigned top, Word base) {
    origin = base;
    size = 1u << top;
    for (unsigned i = 0; i < (HEAP+size)/8+1; ++i) mem[i] = 0;
    mem[0] = HEAP+size;
    mem[928/8] = STREAM;
    mem[936/8] = 1;
    mem[STREAM/8] = 1ULL << 32 | 9;
    mem[ST_CONN_OFF/8] = CONN;
    mem[ST_CONN_COUNT/8] = 1;
    mem[(ST_CONFIG+QUIC_CFG_STREAM_DATA)/8] = 32769;
    mem[(CONN+C_GEN)/8] = 1ULL << 32 | 17;
    mem[(CONN+C_STREAM_HEAD)/8] = 0;
    mem[(CONN+C_PEER_OPEN)/8] = 1;
    mem[(CONN+C_PEER_MAX)/8] = 2;
    mem[(CONN+C_RX_MAX)/8] = base+WIDTH;
    mem[(CONN+C_RX_SEEN)/8] = base;
    mem[(CONN+C_RX_DONE)/8] = base;
    mem[(STREAM+S_CONN_GEN)/8] = 17;
    mem[(STREAM+S_ID)/8] = 1;
    mem[(STREAM+S_NEXT)/8] = ~0ULL;
    mem[(STREAM+S_RX_DONE)/8] = base;
    mem[(STREAM+S_RX_SEEN)/8] = base;
    mem[(STREAM+S_RX_MAX)/8] = base+WIDTH;
    mem[(STREAM+S_RX_FINAL)/8] = ~0ULL;
    mem[944/8] = HEAP;
    mem[952/8] = size;
    for (unsigned i = 0; i < 64; ++i) mem[968/8+i] = ~0ULL;
    mem[968/8+top] = 0;
    mem[HEAP/8] = 1ULL << 32 | top;
    mem[HEAP/8+1] = mem[HEAP/8+2] = ~0ULL;
    mem[(HEAP+size)/8] = 0x48efa98d6503baccULL;
    for (unsigned i = 0; i < WIDTH; ++i) seen[i] = 0;
}

/* The oracle tracks received positions independently of the heap links.
 * On a partial insertion, committed is the exclusive end of the prefix
 * successfully processed before the allocator reports exhaustion. */
static int add(unsigned a, unsigned end, unsigned skip, unsigned seed, unsigned committed, unsigned fin) {
    Word req[] = {CONN, 1, a, end-a, skip, fin};
    Word out[] = {9, 8, 7, 6};
    Word high = mem[(STREAM+S_RX_SEEN)/8];
    if (high < end) high = end;
    Byte *input = (Byte *)source;
    for (unsigned i = 0; i < sizeof(source); ++i) input[i] = (Byte)(seed+37*i);
    if (quic_on_stream_frame(mem, req, input, out+1)) return 1;
    if (out[1] != (committed < end) || out[0] != 9 || out[2] != STREAM || out[3] != 6) return 2;
    if (req[0] != CONN || req[1] != 1 || req[2] != a || req[3] != end-a ||
        req[4] != skip || req[5] != fin) return 3;
    if (mem[(STREAM+S_RX_SEEN)/8] != high || mem[(CONN+C_RX_SEEN)/8] != high ||
        mem[(STREAM+S_RX_FINAL)/8] != (fin ? end : ~0ULL)) return 11;
    for (unsigned i = 0; i < sizeof(source); ++i)
        if (input[i] != (Byte)(seed+37*i)) return 4;
    for (unsigned i = a; i < committed; ++i) {
        if (i < origin) continue;
        if (!seen[i]) expected[i] = input[skip+i-a];
        seen[i] = 1;
    }
    Word ptr = mem[HEAD], used = 0;
    for (unsigned j = 0; j < WIDTH;) {
        if (!seen[j]) { ++j; continue; }
        if (ptr < HEAP+16 || ptr > HEAP+size-24 || ptr%8) return 5;
        Word *r = mem+ptr/8;
        if (r[1] != j || !r[2] || r[2] > WIDTH-j) return 6;
        if (r[-2] < 6 || r[-2] > 12) return 7;
        Word capacity = 1ULL << r[-2];
        if (r[2]+40 > capacity || ptr-16+capacity > HEAP+size) return 8;
        used += capacity;
        const Byte *data = (const Byte *)(r+3);
        for (unsigned i = 0; i < r[2]; ++i, ++j)
            if (!seen[j] || data[i] != expected[j]) return 9;
        ptr = r[0];
    }
    if (ptr || used != mem[960/8] || mem[(HEAP+size)/8] != 0x48efa98d6503baccULL) return 10;
    return 0;
}

static Word prior[(HEAP+MAX)/8+1];

static int unchanged(Word id, Word pos, Word len, Word fin, Word error, Word stream) {
    Word args[] = {CONN,id,pos,len,7,fin}, out[] = {15,16,17,18};
    for (unsigned i = 0; i < (HEAP+size)/8+1; ++i) prior[i] = mem[i];
    if (quic_on_stream_frame(mem,args,(Byte *)source,out+1)) return 12;
    if (out[0] != 15 || out[1] != error || out[2] != stream || out[3] != 18) return 13;
    for (unsigned i = 0; i < (HEAP+size)/8+1; ++i) if (prior[i] != mem[i]) return 14;
    return 0;
}

#define CHECK(x) do { int rc = (x); if (rc) return rc; } while (0)
int run(void) {
    for (unsigned skip = 0; skip < 8; ++skip) {
        for (unsigned delivered = 0; delivered <= 32; delivered += 4) {
            for (unsigned start = 0; start < 40; start += 3) {
                for (unsigned n = 0; n <= 48; n += 4) {
                    init(12, delivered);
                    CHECK(add(start,start+n,skip,41,start+n,0));
                    CHECK(add(start,start+n,skip,77,start+n,0));
                    CHECK(add(0,104,skip,107,104,1));
                }
            }
        }
        init(6,0);
        CHECK(add(2,7,skip,41,7,0));
        CHECK(add(0,15,skip,88,0,1));
    }
    init(12,0);
    CHECK(unchanged(2,0,1,0,ERR_STREAM_LIMIT,0));
    CHECK(unchanged(0,0,1,0,ERR_STREAM_STATE,0));
    CHECK(unchanged(5,0,1,0,ERR_INTERNAL,0));
    CHECK(unchanged(1,WIDTH,1,0,ERR_FLOW_CONTROL,STREAM));
    CHECK(unchanged(2,1ULL<<62,0,0,ERR_FLOW_CONTROL,0));
    CHECK(unchanged(2,(1ULL<<62)-1,1,1,ERR_FLOW_CONTROL,0));
    CHECK(unchanged(1,~0ULL,1,1,ERR_FLOW_CONTROL,0));
    mem[(CONN+C_RX_MAX)/8] = 7;
    CHECK(unchanged(1,3,5,0,ERR_FLOW_CONTROL,STREAM));
    mem[(STREAM+S_RX_FINAL)/8] = 6;
    CHECK(unchanged(1,0,7,0,ERR_FINAL_SIZE,STREAM));
    CHECK(unchanged(1,0,5,1,ERR_FINAL_SIZE,STREAM));
    mem[(STREAM+S_FLAGS)/8] = SF_RX_DONE;
    CHECK(unchanged(1,0,15,1,0,STREAM));
    init(12,0);
    mem[(CONN+C_PEER_OPEN)/8] = 0;
    mem[(CONN+C_STREAM_HEAD)/8] = ~0ULL;
    mem[STREAM/8] = 9;
    CHECK(add(0,15,5,67,15,1));
    return 0;
}

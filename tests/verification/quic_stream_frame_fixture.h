#include "quic_peer_stream_layout.h"

typedef unsigned long long Word;
typedef unsigned char Byte;

extern Word quic_on_stream_frame(Word *, const Word *, const Byte *, Word *);

enum { CONN = ST_FIXED, STREAM = CONN+C_SIZE, HEAD = (STREAM+304)/8,
       HEAP = (STREAM+S_SIZE+63)&~63, MAX = 4096, WIDTH = 192 };
static Word mem[(HEAP+MAX)/8+1];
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

/* NEW_CONNECTION_ID wire, connection and queue boundary vectors. */
typedef unsigned long long u64;
typedef unsigned char byte;
#define NONE (~0ULL)
enum { BASE = 24, FLAGS = 72, CURRENT = 104, SPARE = 160, FLOOR = 216, QUEUE = 224 };
enum action { KEEP, FILL, CURRENT_ONLY, PROMOTE, BOTH, CLEAR };
extern u64 quic_frame_new_cid(u64 *, const u64 *, const byte *, u64 *);
static u64 state[326], expected[326];
static _Alignas(8) byte wire[96], snapshot[96];

static unsigned number(unsigned pos, u64 x, unsigned width) {
    for (unsigned i = 0; i < width; ++i)
        wire[pos+i] = (byte)(x >> ((width-1-i)*8));
    wire[pos] |= width == 1 ? 0 : width == 2 ? 64 : width == 4 ? 128 : 192;
    return pos+width;
}

static int invoke(unsigned begin, unsigned end, unsigned status, unsigned error, unsigned next) {
    u64 request[4] = {BASE, begin, end, 24};
    u64 out[4] = {111, 222, 333, 444};
    for (unsigned i = 0; i < sizeof(wire); ++i) snapshot[i] = wire[i];
    if (quic_frame_new_cid(state, request, wire, out+1) != status) return 1;
    if (out[0] != 111 || out[3] != 444) return 2;
    if (out[1] != (status ? 222 : error) || out[2] != (status ? 333 : next)) return 3;
    if (request[0] != BASE || request[1] != begin || request[2] != end || request[3] != 24) return 4;
    for (unsigned i = 0; i < sizeof(wire); ++i) if (snapshot[i] != wire[i]) return 5;
    for (unsigned i = 0; i < 326; ++i) if (state[i] != expected[i]) return 6;
    return 0;
}

static int check(unsigned start, unsigned w, unsigned v, unsigned n, u64 seq, u64 prior,
                 u64 active, u64 spare, u64 floor, u64 pending, unsigned err,
                 enum action action, u64 queued, int empty) {
    for (unsigned i = 0; i < 326; ++i) state[i] = 0x9393939393939393ULL ^ i;
    u64 *s = state + BASE/8, *e = expected + BASE/8;
    s[FLAGS/8] = 0x1234;
    s[CURRENT/8] = empty ? 0 : 8;
    s[CURRENT/8 + 4] = active;
    s[SPARE/8] = 12;
    s[SPARE/8 + 4] = spare;
    s[FLOOR/8] = floor;
    s[QUEUE/8] = pending;
    for (unsigned i = 0; i < 326; ++i) expected[i] = state[i];

    unsigned id = number(number(start, seq, w), prior, v);
    wire[id++] = (byte)n;
    unsigned end = id + n + 16;
    for (unsigned j = id; j < end; ++j) wire[j] = (byte)(j*197 + 37);
    for (unsigned j = start; j < end; ++j) {
        int r = invoke(start, j, 2, 0, 0);
        if (r) return 10+r;
    }
    if (prior > seq || !n || n > 20) return invoke(start, end, 2, 0, 0);
    if (!err) {
        e[FLOOR/8] = prior > floor ? prior : floor;
        e[QUEUE/8] = queued;
        if (action == PROMOTE || action == BOTH)
            for (unsigned j = 0; j < 7; ++j) e[CURRENT/8+j] = s[SPARE/8+j];
        if (action == CLEAR || action == PROMOTE) e[SPARE/8+4] = NONE;
        if (action == PROMOTE || action == BOTH || action == CURRENT_ONLY)
            e[FLAGS/8] |= 65536;
        if (action == FILL || action == CURRENT_ONLY || action == BOTH) {
            u64 *slot = e + (action == CURRENT_ONLY ? CURRENT : SPARE)/8;
            slot[0] = n;
            slot[4] = seq;
            byte *bytes = (byte *)slot;
            for (unsigned j = 0; j < 24; ++j) bytes[8+j] = j < n ? wire[id+j] : 0;
            for (unsigned j = 0; j < 16; ++j) bytes[40+j] = wire[id+n+j];
        }
    }
    return invoke(start, end+3, 0, err, end);
}

int run(void) {
    for (unsigned i = 0; i < 8; ++i)
        for (unsigned w = 1; w <= 8; w *= 2)
            for (unsigned v = 1; v <= 8; v *= 2)
                for (unsigned n = 0; n <= 21; ++n) {
                    int r = check(i,w,v,n,5,1,2,NONE,0,NONE,0,FILL,NONE,0);
                    if (r) return r;
                }
#define TEST(seq, prior, active, spare, floor, pending, err, act, queued, empty) \
    do { if (check(5,8,8,13,seq,prior,active,spare,floor,pending,err,act,queued,empty)) \
        return __LINE__; } while (0)
    TEST(2,3,0,NONE,0,NONE,0,KEEP,NONE,0);
    TEST(3,1,0,NONE,0,NONE,10,KEEP,NONE,1);
    TEST(3,1,0,NONE,0,NONE,0,CURRENT_ONLY,0,0);
    TEST(3,1,0,3,0,NONE,0,PROMOTE,0,0);
    TEST(4,1,0,3,0,NONE,0,BOTH,0,0);
    TEST(4,3,1,2,0,NONE,9,KEEP,NONE,0);
    TEST(4,1,0,3,0,2,9,KEEP,2,0);
    TEST(4,2,4,1,0,NONE,0,CLEAR,1,0);
    TEST(5,2,4,1,0,NONE,0,FILL,1,0);
    TEST(5,2,4,1,0,0,9,KEEP,0,0);
    TEST(5,2,4,3,0,NONE,9,KEEP,NONE,0);
    TEST(4,2,4,3,0,NONE,0,KEEP,NONE,0);
    TEST(3,1,4,3,2,1,0,KEEP,1,0);
    TEST(1,0,4,3,2,0,9,KEEP,0,0);
    TEST(1,0,4,3,2,NONE,0,KEEP,1,0);
    TEST(1,0,4,3,2,1,0,KEEP,1,0);
    TEST((1ULL<<62)-1,0,0,NONE,0,NONE,0,FILL,NONE,0);
    return 0;
}

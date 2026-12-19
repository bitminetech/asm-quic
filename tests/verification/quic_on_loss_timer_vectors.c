/* Verify the complete state delta, including the detector and probe children. */
typedef unsigned long long u64;
extern u64 quic_on_loss_timer(u64 *, const u64 *);
enum { CONN = 1536, RING = 6144, CAP = 4, WORDS = 1024, NOW = 200000 };
#define NONE (~0ULL)
#define SPACE(i) (CONN + 344 + 496 * (i))
#define AT(a, off) (a)[(off) / 8]
#define S(off) AT(state, off)
#define W(off) AT(want, off)
static u64 state[WORDS], want[WORDS];

static void prepare(void) {
    for (unsigned i = 0; i < WORDS; ++i) state[i] = 0;
    S(0) = sizeof(state);
    S(208) = NOW;
    S(912) = CONN;
    S(920) = 1;
    S(928) = CONN + 2520;
    S(CONN) = (1ULL << 32) | 1;
    S(CONN + 8) = 2;
    S(CONN + 2096) = 300;
    S(CONN + 2192) = RING;
    S(CONN + 2200) = CAP;
    S(CONN + 2208) = CAP - 1;
    S(CONN + 2272) = 4000;
    S(CONN + 2280) = 500;
    S(CONN + 2288) = NONE;
    S(CONN + 2304) = NOW;
    S(RING + CAP * 128) = 7168;
    S(RING + CAP * 128 + 8) = 8;
    for (unsigned i = 0; i < 3; ++i) {
        S(SPACE(i)+16) = NONE;
        S(SPACE(i)+56) = NONE;
        S(SPACE(i)+64) = NONE;
        S(SPACE(i)+384) = 900+i;
    }
    state[WORDS-1] = 0x0123456789abcdefULL;
}

static void snapshot(void) {
    for (unsigned i = 0; i < WORDS; ++i) want[i] = state[i];
}

static int check(void) {
    u64 arg[3] = {44, CONN, 66};
    if (quic_on_loss_timer(state, arg+1)) return 1;
    if (arg[0] != 44 || arg[1] != CONN || arg[2] != 66) return 2;
    for (unsigned i = 0; i < WORDS; ++i) if (state[i] != want[i]) return 3;
    return 0;
}

static int probe(unsigned selected, u64 count) {
    prepare();
    S(CONN + 72) = 8;
    S(CONN + 2296) = count;
    S(CONN + 2216) = 2;
    S(SPACE(selected)+488) = 2;
    S(SPACE(selected)+64) = 9000;
    for (unsigned j = 0; j < 2; ++j) {
        unsigned off = RING + (j ? 0 : CAP-1) * 128;
        S(off) = j+1;
        S(off+8) = 8000+j*1000;
        S(off+16) = 100 | (selected << 16) | (3ULL << 24) | (1ULL << 32);
        S(off+24) = 1;
        S(off+32) = (7ULL << 48) | (700-j*100);
    }
    snapshot();
    W(SPACE(selected)) |= 8;
    if (selected != 2) W(SPACE(selected)+384) = 600;
    W(CONN+2296) = count == NONE ? NONE : count+1;
    W(CONN+2304) = count >= 63 ? NONE-1 : 9000 + ((6000ULL + 300*(selected == 2)) << (count+1));
    return check();
}

static int anti(unsigned keys, unsigned expected) {
    prepare();
    S(SPACE(1)) = keys;
    snapshot();
    W(SPACE(expected)) |= 8;
    W(CONN+2296) = 1;
    W(CONN+2304) = NOW+12000;
    return check();
}

static int loss(unsigned i) {
    prepare();
    S(CONN+2216) = 1;
    const unsigned record = RING + 128*(CAP-1);
    S(record) = 7;
    S(record+8) = NOW-10000;
    S(record+16) = 100 | (i<<16) | (1ULL<<24);
    S(SPACE(i)+16) = 10;
    S(SPACE(i)+56) = NOW;
    S(SPACE((i+1)%3)+56) = NOW+1;
    snapshot();
    W(record+16) &= ~(1ULL<<24);
    W(CONN+2208) = W(CONN+2216) = 0;
    W(SPACE(i)+56) = NONE;
    W(CONN+2304) = NOW+1;
    return check();
}

int run(void) {
    for (unsigned i = 0; i < 3; ++i) {
        int r = probe(i,0);
        if (r) return 10 + 4*i + r;
        if ((r = probe(i,16))) return 30 + 4*i + r;
        if ((r = probe(i,63))) return 50 + 4*i + r;
        if ((r = probe(i,NONE))) return 70 + 4*i + r;
        if ((r = loss(i))) return 90 + 4*i + r;
    }
    if (anti(0,0)) return 111;
    if (anti(2,1)) return 112;
    if (anti(6,0)) return 113;
    prepare();
    S(SPACE(0)+56) = S(SPACE(1)+56) = NOW;
    snapshot();
    W(SPACE(0)+56) = NONE;
    return check();
}

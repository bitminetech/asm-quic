/* Check ACK ranges by rebuilding maximal runs from packet membership. */
typedef unsigned long long word;
extern word quic_recv_pn(word *space, const word *pn, word *seen);

enum { WORDS = 496 / 8, COUNT = 72 / 8, FIRST = 80 / 8, LIMIT = 12 };
static word state[WORDS+2], expected[WORDS+2];

static unsigned ranges(word *space, word base, word bits) {
    unsigned n = 0, i = 64;
    while (i && n < LIMIT) {
        --i;
        if (!((bits >> i) & 1)) continue;
        unsigned hi = i;
        while (i && ((bits >> (i-1)) & 1)) --i;
        space[FIRST + 2*n] = base + i;
        space[FIRST + 2*n+1] = base + hi;
        ++n;
    }
    space[COUNT] = n;
    return n;
}

static int check(word base, word bits, unsigned k, word salt) {
    for (unsigned i = 0; i < WORDS + 2; ++i)
        state[i] = salt + 0x9e3779b97f4a7c15ULL * (i + 1);
    ranges(state+1, base, bits);
    for (unsigned i = 0; i < WORDS + 2; ++i)
        expected[i] = state[i];
    ranges(expected+1, base, bits | (1ULL << k));
    word pn[] = {41,base+k,59}, seen[] = {77,~salt,88};
    word status = quic_recv_pn(state+1, pn+1, seen+1);
    if (status) return 1;
    if (pn[0]!=41 || pn[1]!=base+k || pn[2]!=59) return 2;
    if (seen[0]!=77 || seen[1]!=((bits>>k)&1) || seen[2]!=88) return 3;
    for (unsigned i = 0; i < WORDS + 2; ++i)
        if (state[i] != expected[i]) return 4;
    return 0;
}

int run(void) {
    static const word offsets[] = {0, (1ULL<<32)-32, (1ULL<<62)-64};
    unsigned cases = 0;
    for (unsigned b=0; b<3; ++b) {
        for (unsigned seed=0; seed<1024; ++seed) {
            /* Mirror ten low bits at bit 28 and add two separated end groups. */
            word mask = seed | ((word)seed << 28) | (3ULL<<54) | (1ULL<<63);
            for (unsigned k=0; k<64; ++k) {
                int err = check(offsets[b], mask, k, ++cases);
                if (err) return err;
            }
        }
        for (unsigned n=0; n<=12; ++n) {
            word mask = 0;
            for (unsigned j=0; j<n; ++j) mask |= 1ULL<<(4*j+8);
            for (unsigned k=0; k<64; ++k) {
                int err = check(offsets[b], mask, k, ++cases);
                if (err) return err;
            }
        }
    }
    static const word invalid[] = {13,14,255,1ULL<<32,1ULL<<63,~0ULL};
    for (unsigned j=0; j<6; ++j) {
        for (unsigned i=0; i<WORDS+2; ++i)
            state[i] = expected[i] = 0xd329d574c9a3203ULL * (i + j + 3);
        state[1+COUNT] = expected[1+COUNT] = invalid[j];
        word pn[] = {11, j, 22}, seen[] = {33, ~invalid[j], 44};
        if (quic_recv_pn(state+1, pn+1, seen+1) != 2) return 6;
        if (pn[0]!=11 || pn[1]!=j || pn[2]!=22) return 7;
        if (seen[0]!=33 || seen[1]!=~invalid[j] || seen[2]!=44) return 8;
        for (unsigned i=0; i<WORDS+2; ++i)
            if (state[i] != expected[i]) return 9;
        ++cases;
    }
    return cases == 199110 ? 0 : 5;
}

#ifdef __APPLE__
int main(void) { return run(); }
#endif

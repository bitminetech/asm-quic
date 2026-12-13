/* Compare compaction with a snapshot of the original block and its ranges. */
typedef unsigned long long word;
typedef unsigned char byte;
enum { CAP=4080, WORDS=496/8, BLOCK=392/8, BASE=400/8, DONE=408/8,
       COUNT=416/8, RANGES=424/8 };
extern word quic_crx_compact(word *, byte *);
static volatile word state[WORDS+2], expect[WORDS+2];
static volatile byte data[CAP+16], prior[CAP+16];
static unsigned cases;

static int check(unsigned n, unsigned first, unsigned done, unsigned spread) {
    ++cases;
    for (unsigned i=0; i<WORDS+2; ++i)
        state[i] = (i + cases) * 0x9e3779b97f4a7c15ULL;
    for (unsigned i=0; i<CAP+16; ++i)
        prior[i] = data[i] = (byte)(i*97 + (i>>4)*11 + cases*79);
    volatile word *s = state+1, *w = expect+1;
    s[BLOCK] = 4096;
    s[BASE] = (cases & 1) ? (1ULL<<32)-1 : 0;
    s[DONE] = done;
    s[COUNT] = n;
    unsigned end = 0;
    for (unsigned j=0; j<n; ++j) {
        unsigned start = j ? end + 1 + (j*7+cases)%31 : 0;
        end = j ? start + 1 + ((cases*17 + j*29)%64) : first;
        if (j && j+1 == n && spread) end = CAP;
        if (end > CAP || start >= end) return 1;
        s[RANGES+2*j] = start;
        s[RANGES+2*j+1] = end;
    }
    for (unsigned i=0; i<WORDS+2; ++i) expect[i] = state[i];
    w[BASE] += done;
    w[DONE] = 0;
    unsigned drop = n && done == first;
    w[COUNT] = n - drop;
    for (unsigned j=0; j<n; ++j) {
        unsigned k = j+drop < n ? j+drop : j;
        word lo = s[RANGES+2*k], hi = s[RANGES+2*k+1];
        w[RANGES+2*j] = lo > done ? lo-done : 0;
        w[RANGES+2*j+1] = hi-done;
    }
    if (quic_crx_compact((word*)s, (byte*)data+8) != 0) return 2;
    for (unsigned i=0; i<WORDS+2; ++i)
        if (state[i] != expect[i]) return 3;
    for (unsigned i=0; i<CAP+16; ++i) {
        unsigned from = i>=8 && i<8+end-done ? i+done : i;
        if (data[i] != prior[from]) return 4;
    }
    return 0;
}

/* Exercise metadata boundaries without consulting out-of-range payload bytes. */
static int boundary(unsigned test) {
    ++cases;
    for (unsigned i=0; i<WORDS+2; ++i)
        state[i] = (i+test+7) * 0xfecbd123456789bbULL;
    for (unsigned i=0; i<CAP+16; ++i)
        prior[i] = data[i] = (byte)(3*i + 7*test);
    volatile word *s = state+1;
    s[BLOCK]=4096; s[BASE]=0; s[DONE]=1; s[COUNT]=1;
    s[RANGES]=0; s[RANGES+1]=16;
    s[RANGES+2]=24; s[RANGES+3]=32;
    word code=2, max=(1ULL<<62)-1;
    switch (test) {
    case 0: s[COUNT]=5; break;
    case 1: s[COUNT]=~0ULL; break;
    case 2: s[COUNT]=0; break;
    case 3: s[RANGES+1]=0; break;
    case 4: s[RANGES]=1; break;
    case 5: s[DONE]=17; break;
    case 6: s[DONE]=~0ULL; break;
    case 7: s[COUNT]=2; s[RANGES+2]=16; break;
    case 8: s[COUNT]=2; s[RANGES+2]=15; break;
    case 9: s[COUNT]=2; s[RANGES+3]=23; break;
    case 10: s[BASE]=max-15; break;
    case 11: s[BASE]=~0ULL; break;
    case 12: s[RANGES+1]=~0ULL; break;
    case 13: s[RANGES+1]=CAP+1; code=1; break;
    case 14: s[RANGES+1]=max; code=1; break;
    case 15: s[COUNT]=2; s[RANGES+3]=CAP+1; code=1; break;
    case 16: s[COUNT]=0; s[DONE]=0; s[BASE]=max; code=0; break;
    case 17: s[COUNT]=0; s[DONE]=0; s[BASE]=max+1; break;
    case 18: s[DONE]=0; s[RANGES]=4; code=0; break;
    case 19: s[DONE]=0; s[BASE]=max-16; code=0; break;
    case 20: s[DONE]=0; s[RANGES+1]=CAP+1; code=1; break;
    case 21: s[DONE]=0; s[RANGES]=16; break;
    case 22: s[BASE]=max-CAP; s[RANGES+1]=CAP+1; break;
    case 23: s[COUNT]=2; s[RANGES+2]=9; s[RANGES+3]=CAP+1; break;
    }
    for (unsigned i=0; i<WORDS+2; ++i) expect[i]=state[i];
    if (quic_crx_compact((word*)s,(byte*)data+8) != code) return 10+test;
    for (unsigned i=0; i<WORDS+2; ++i)
        if (state[i]!=expect[i]) return 40+test;
    for (unsigned i=0; i<CAP+16; ++i)
        if (data[i]!=prior[i]) return 70+test;
    return 0;
}

int run(void) {
    int rc = check(0,0,0,0);
    if (rc) return rc;
    for (unsigned done=0; done<=CAP; ++done) {
        rc = check(1,CAP,done,0);
        if (rc) return rc;
    }
    for (unsigned n=1; n<=4; ++n)
        for (unsigned first=1; first<=64; ++first)
            for (unsigned done=0; done<=first; ++done)
                for (unsigned spread=0; spread<(n==1 ? 1 : 2); ++spread) {
                    rc = check(n,first,done,spread);
                    if (rc) return rc;
                }
    for (unsigned test=0; test<24; ++test) {
        rc = boundary(test);
        if (rc) return rc;
    }
    return cases==19114 ? 0 : 5;
}

#ifdef __APPLE__
int main(void) { return run(); }
#endif

typedef unsigned long long Word;
typedef unsigned char Byte;

extern Word quic_segment_add(Word *, const Word *, const Byte *, Word *);

enum { STREAM = 1536, HEAD = (STREAM+304)/8, HEAP = 2048, MAX = 4096, WIDTH = 192 };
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
    mem[(STREAM+312)/8] = base;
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
static int add(unsigned a, unsigned end, unsigned skip, unsigned seed, unsigned committed) {
    Word req[4] = {STREAM, origin+a, origin+end, skip};
    Word out[3] = {9, 8, 7};
    Byte *input = (Byte *)source;
    for (unsigned i = 0; i < sizeof(source); ++i) input[i] = (Byte)(seed+37*i);
    if (quic_segment_add(mem, req, input, out+1)) return 1;
    if (out[1] != (committed < end) || out[0] != 9 || out[2] != 7) return 2;
    if (req[0] != STREAM || req[1] != origin+a || req[2] != origin+end || req[3] != skip) return 3;
    for (unsigned i = 0; i < sizeof(source); ++i)
        if (input[i] != (Byte)(seed+37*i)) return 4;
    for (unsigned i = a; i < committed; ++i) {
        if (!seen[i]) expected[i] = input[skip+i-a];
        seen[i] = 1;
    }
    Word ptr = mem[HEAD], used = 0;
    for (unsigned j = 0; j < WIDTH;) {
        if (!seen[j]) { ++j; continue; }
        if (ptr < HEAP+16 || ptr > HEAP+size-24 || ptr%8) return 5;
        Word *r = mem+ptr/8;
        if (r[1] != origin+j || !r[2] || r[2] > WIDTH-j) return 6;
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

int run(void) {
    for (unsigned shift = 0; shift < 8; ++shift) {
        for (unsigned mask = 0; mask < 16; ++mask) {
            for (unsigned a = 0; a <= 32; a += 4) {
                for (unsigned b = a; b <= 40; b += 4) {
                    init(12, mask & 1 ? (1ULL<<62)-WIDTH-1 : 0);
                    for (unsigned j = 0; j < 4; ++j) {
                        if (mask & (1u<<j)) {
                            unsigned at = 5+8*j;
                            int r = add(at, at+3, 7-shift, j, at+3);
                            if (r) return r;
                        }
                    }
                    int r = add(a, b, shift, 121, b);
                    if (r) return 10+r;
                    r = add(0, WIDTH, shift, 251, WIDTH);
                    if (r) return 20+r;
                    r = add(a, b, shift, 17, b);
                    if (r) return 30+r;
                }
            }
        }
        init(7, 0);
        int r = add(4, 8, shift, 7, 8);
        if (r) return 40+r;
        r = add(0, 12, shift, 47, 8);
        if (r) return 50+r;
        r = add(8, 12, shift, 85, 8);
        if (r) return 60+r;
        r = add(0, 8, shift, 131, 8);
        if (r) return 70+r;
    }
    return 0;
}

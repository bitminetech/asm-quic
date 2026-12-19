/* Compare every state byte, including the allocator and the unused tails. */
typedef unsigned long long u64;
typedef unsigned char byte;
extern u64 quic_crypto_out(void *, const byte *, const u64 *);

enum { HEAP = 16384, TLS = HEAP+16, LEN = TLS+720, SEND = HEAP+8192,
       END = HEAP+16384, CONTEXT = 1480+344+368 };
enum mode { REUSE, EXACT, SPLIT, FULL };
static u64 actual[END/8+2], expected[END/8+2];
static byte message[4096] __attribute__((aligned(8)));
#define S(i) actual[1+(i)/8]
#define W(i) expected[1+(i)/8]
#define FREE (1ULL << 32)
#define NIL (~0ULL)

static int check(enum mode mode, unsigned space, u64 old, u64 used, u64 n) {
    const unsigned slot = CONTEXT+space*496;
    const int fresh = mode != REUSE;
    const u64 offset = fresh ? 0 : old;
    const u64 sent = fresh ? 0 : old/2;
    const u64 status = (n > 4080 || used > 7440-n || offset > 4080-n) ? 1 : mode == FULL ? 2 : 0;
    u64 request[3] = {slot,LEN,n};
    for (unsigned i = 0; i < END/8+2; ++i) actual[i] = (i+11)*0x9e3779b97f4a7c15ULL;
    S(0) = END;
    S(944) = HEAP;
    S(952) = 16384;
    S(960) = mode == SPLIT ? 8192 : mode == EXACT ? 12288 : 16384;
    for (unsigned i = 0; i < 64; ++i) S(968+8*i) = NIL;
    S(HEAP) = 13;
    S(SEND) = mode == SPLIT ? FREE+13 : mode == EXACT ? FREE+12 : mode == FULL ? 13 : 12;
    if (mode == EXACT || mode == REUSE) S(SEND+4096) = 12;
    if (mode == SPLIT || mode == EXACT) {
        S(968+8*(mode == SPLIT ? 13 : 12)) = 8192;
        S(SEND+8) = NIL;
        S(SEND+16) = NIL;
    }
    S(LEN) = used;
    S(slot) = fresh ? 0 : SEND+16;
    S(slot+8) = old;
    S(slot+16) = old/2;
    for (unsigned i = 0; i < END/8+2; ++i) expected[i] = actual[i];
    if (!status) {
        if (fresh) {
            W(960) += 4096;
            W(968+8*(mode == SPLIT ? 13 : 12)) = NIL;
            W(SEND) = 12;
            if (mode == SPLIT) {
                W(SEND+4096) = FREE+12;
                W(SEND+4104) = NIL;
                W(SEND+4112) = NIL;
                W(968+8*12) = 12288;
            }
        }
        W(slot) = SEND+16;
        W(slot+8) = offset+n;
        W(slot+16) = sent;
        W(LEN) = used+n;
        byte *b = (byte *)(expected+1);
        for (unsigned i = 0; i < n; ++i) {
            b[SEND+16+offset+i] = message[i];
            b[LEN+8+used+i] = message[i];
        }
    }
    if (quic_crypto_out(actual+1, message, request) != status) return 1;
    for (unsigned i = 0; i < END/8+2; ++i) if (expected[i] != actual[i]) return 2;
    if (request[0] != slot || request[1] != LEN || request[2] != n) return 3;
    for (unsigned i = 0; i < sizeof(message); ++i) if (message[i] != (byte)(i*73+15)) return 4;
    return 0;
}

int run(void) {
    for (unsigned i = 0; i < sizeof(message); ++i) message[i] = (byte)(i*73+15);
    for (unsigned space = 0; space < 3; ++space) {
        for (unsigned mode = REUSE; mode <= FULL; ++mode) {
            for (unsigned j = 0; j < 16; ++j) {
                if (check(mode,space,j,15-j,17+j)) return 10+mode;
                if (check(mode,space,j,3360+j,4080-j)) return 20+mode;
                if (check(mode,space,j,3361+j,4080-j)) return 30+mode;
            }
            if (check(mode,space,0,7440,0)) return 40+mode;
            if (check(mode,space,0,0,4081)) return 50+mode;
            if (check(mode,space,0,NIL,1)) return 60+mode;
        }
        if (check(REUSE,space,4080,0,1)) return 70;
        if (check(REUSE,space,4079,0,1)) return 71;
        if (check(REUSE,space,NIL,0,1)) return 72;
    }
    return 0;
}

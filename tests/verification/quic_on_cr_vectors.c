/* CertificateRequest bodies for the pinned ETHLIB wire and placement rules. */
typedef unsigned long long u64;
typedef unsigned char byte;
extern u64 quic_on_cr(const byte *, const u64 *, u64 *);
enum { BAD = 0x132, ILLEGAL = 0x12f, MISSING = 0x16d, NO_MATCH = 0x128 };
static byte storage[4096] __attribute__((aligned(8)));
static byte wire[4080];

static void put16(unsigned pos, unsigned value) {
    wire[pos] = value >> 8;
    wire[pos+1] = value;
}

static int check(unsigned n, u64 expected) {
    for (unsigned shift = 0; shift < 8 && shift+n <= 4080; ++shift) {
        u64 span[2] = {shift, shift+n};
        u64 result[] = {0x1122334455667788ULL, ~expected, 0xfedcba9876543210ULL};
        for (unsigned j = 0; j < n; ++j) storage[shift+j] = wire[j];
        storage[shift+n] = 0xa5;
        if (quic_on_cr(storage, span, result+1) || result[1] != expected ||
            result[0] != 0x1122334455667788ULL || result[2] != 0xfedcba9876543210ULL ||
            span[0] != shift || span[1] != shift+n || storage[shift+n] != 0xa5) return 1;
        for (unsigned j = 0; j < n; ++j)
            if (storage[shift+j] != wire[j]) return 1;
    }
    return 0;
}

static unsigned sig(unsigned pos, unsigned scheme) {
    put16(pos, 13);
    put16(pos+2, 4);
    put16(pos+4, 2);
    put16(pos+6, scheme);
    return pos+8;
}

int run(void) {
    put16(1, 8);
    sig(3, 0x0403);
    for (unsigned len = 0; len < 11; ++len)
        if (check(len, BAD)) return 1;
    if (check(11, 0) || check(12, BAD)) return 2;
    put16(1, 0);
    if (check(3, MISSING)) return 3;
    wire[0] = 1;
    put16(2, 0);
    if (check(4, ILLEGAL) || check(1, BAD)) return 4;
    wire[0] = 0;
    put16(1, 8);
    sig(3, 0x0807);
    if (check(11, NO_MATCH)) return 5;
    for (unsigned n = 0; n < 65536; ++n) {
        put16(7, n);
        if (check(11, n == 2 ? NO_MATCH : BAD)) return 6;
    }
    sig(3, 0x0403);
    put16(1, 12);
    put16(13, 0);
    for (unsigned k = 0; k < 65536; ++k) {
        put16(11, k);
        unsigned blocked = k == 0 || k == 1 || k == 10 || k == 13 || k == 14 ||
            k == 15 || k == 16 || k == 19 || k == 20 || k == 21 || k == 41 ||
            k == 42 || k == 43 || k == 44 || k == 45 || k == 49 || k == 51 || k == 57;
        if (check(15, blocked ? ILLEGAL : 0)) return 7;
    }
    put16(11, 0xffff);
    put16(15, 0xffff);
    put16(17, 0);
    put16(1, 16);
    if (check(19, ILLEGAL) || check(20, ILLEGAL)) return 8;
    put16(1, 17);
    if (check(20, BAD)) return 9;
    for (unsigned n = 0; n <= 256; ++n) {
        put16(1, n+6);
        put16(3, 13);
        put16(5, n+2);
        put16(7, n);
        for (unsigned i = 0; i < n; ++i) wire[9+i] = 0;
        if (check(n+9, (n && !(n&1)) ? NO_MATCH : BAD)) return 10;
        if (!(n&1)) for (unsigned i = 0; i < n; i += 2) {
            put16(9+i, 0x0403);
            if (check(n+9, 0)) return 11;
            put16(9+i, 0);
        }
    }
    put16(1, 4076);
    for (unsigned i = 0; i < 1017; ++i) {
        put16(3+4*i, 0x8000+i);
        put16(5+4*i, 0);
    }
    sig(4071, 0x0403);
    if (check(4079, 0)) return 12;
    put16(4067, 0x8000);
    if (check(4079, ILLEGAL)) return 13;
    put16(1, 4077);
    put16(3, 0xabcd);
    put16(5, 4065);
    sig(4072, 0x0403);
    if (check(4080, 0)) return 14;
    return 0;
}

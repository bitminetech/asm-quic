typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_cert_alg(const byte *, const word *, word *);

static int check(const byte *bytes, word n, word kind) {
    const word count[3] = {0x65, n, 0x87};
    word out[3] = {0x12, ~kind, 0x34};
    if (quic_cert_alg(bytes, count + 1, out + 1) != 0) return 1;
    if (out[0] != 0x12 || out[1] != kind || out[2] != 0x34) return 2;
    return 0;
}

static const byte p256[] = {6, 8, 0x2a, 0x86, 0x48, 0xce, 0x3d, 4, 3, 2};
static const byte ed[] = {6, 3, 0x2b, 0x65, 0x70};

static int variations(const byte *canonical, unsigned n, word kind) {
    _Alignas(8) byte bytes[16] = {0};
    for (unsigned i = 0; i < n; ++i) bytes[i] = canonical[i];
    for (unsigned length = 0; length <= sizeof bytes; ++length) {
        int rc = check(bytes, length, length == n ? kind : 0);
        if (rc) return rc;
    }
    for (unsigned i = 0; i < n; ++i) {
        for (unsigned x = 0; x < 256; ++x) {
            bytes[i] = (byte)x;
            int rc = check(bytes, n, x == canonical[i] ? kind : 0);
            if (rc) return rc + 2;
        }
        bytes[i] = canonical[i];
    }
    bytes[n] = 5;
    return check(bytes, n + 2, 0);
}

int run(void) {
    _Alignas(8) static const byte indefinite[] = {6, 0x80, 0x2b, 0x65, 0x70, 0, 0};
    _Alignas(8) static const byte long_form[] = {6, 0x81, 3, 0x2b, 0x65, 0x70};
    _Alignas(8) static const byte sequence[] = {0x30, 5, 6, 3, 0x2b, 0x65, 0x70};
    if (check((const byte *)0, 0, 0)) return 7;
    if (check(indefinite, sizeof indefinite, 0)) return 8;
    if (check(long_form, sizeof long_form, 0)) return 9;
    if (check(sequence, sizeof sequence, 0)) return 10;
    int rc = variations(p256, sizeof p256, 1);
    if (rc) return 20 + rc;
    rc = variations(ed, sizeof ed, 2);
    return rc ? 30 + rc : 0;
}

int main(void) { return run(); }

/* Expected values follow ETHLIB ByteOrder.ofBE and the TLS certificate layout. */
typedef unsigned long long u64;
extern u64 quic_rd24(const unsigned char *, const u64 *, u64 *);
extern u64 quic_on_cert(const unsigned char *, const unsigned char *);

int run(void) {
    const u64 sentinel = 0xa5a5a5a5a5a5a5a5ULL;
    const unsigned char field[][8] __attribute__((aligned(8))) = {
        {0, 0, 0}, {0x12, 0x34, 0x56}, {0xff, 0xff, 0xff},
    };
    const u64 expected[] = {0, 0x123456, 0xffffff};
    const u64 counts[] = {0, 1, 2, 3, 8};

    for (unsigned i = 0; i < sizeof(field) / sizeof(field[0]); ++i) {
        for (unsigned j = 0; j < sizeof(counts) / sizeof(counts[0]); ++j) {
            u64 result[] = {sentinel, sentinel, sentinel};
            // A zero-length extent requires no readable wire bytes.
            const unsigned char *input = counts[j] ? field[i] : (const unsigned char *)0;
            u64 status = quic_rd24(input, &counts[j], &result[1]);
            if (status != (counts[j] < 3 ? 2 : 0)) return 1;
            if (result[1] != (counts[j] < 3 ? sentinel : expected[i])) return 2;
            if (result[0] != sentinel || result[2] != sentinel) return 3;
        }
    }

    enum { DECODE = 0x100 + 50, BAD_CERT = 0x100 + 42,
           ILLEGAL = 0x100 + 47, CERT_REQUIRED = 0x100 + 116 };
    struct cert_case { unsigned size; u64 status; unsigned char bytes[12]; };
    const struct cert_case cases[] = {
        {0, DECODE, {0}},
        {1, ILLEGAL, {1}},
        {1, DECODE, {0}},
        {2, DECODE, {0, 0}},
        {3, DECODE, {0, 0, 0}},
        {4, DECODE, {0, 0, 0, 1}},
        {4, CERT_REQUIRED, {0, 0, 0, 0}},
        {5, DECODE, {0, 0, 0, 1, 0}},
        {6, DECODE, {0, 0, 0, 2, 0, 0}},
        {7, DECODE, {0, 0, 0, 3, 0, 0, 1}},
        {11, BAD_CERT, {0, 0, 0, 7, 0, 0, 1, 0xff, 0, 0, 0}},
    };
    for (unsigned offset = 0; offset < 8; ++offset) {
        unsigned char storage[24] __attribute__((aligned(8)));
        unsigned char *wire = storage + offset;
        for (unsigned i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
            for (unsigned j = 0; j < cases[i].size; ++j) wire[j] = cases[i].bytes[j];
            if (quic_on_cert(wire, wire + cases[i].size) != cases[i].status) return 4;
        }
    }
    return 0;
}

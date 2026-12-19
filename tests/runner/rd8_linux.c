/* Expected values follow ETHLIB ByteOrder.ofBE and the TLS vector layouts. */
typedef unsigned long long u64;
typedef u64 (*parser)(const unsigned char *, const unsigned char *);

extern u64 parse_with_tls(parser, const unsigned char *, const unsigned char *, unsigned char *);
extern u64 quic_rd8(const unsigned char *, const u64 *, u64 *);
extern u64 quic_on_server_hello(const unsigned char *, const unsigned char *);
extern u64 quic_alpn_libp2p(const unsigned char *, const u64 *, u64 *);
extern u64 quic_on_cr(const unsigned char *, const u64 *, u64 *);
extern u64 quic_on_cert(const unsigned char *, const unsigned char *);
extern u64 quic_on_client_hello(const unsigned char *, const unsigned char *);

static u64 request(const unsigned char *wire, const unsigned char *end) {
    const u64 first = (u64)wire & 7;
    const u64 span[2] = {first, first + (u64)(end - wire)};
    u64 outcome = ~0ULL;
    return quic_on_cr(wire - first, span, &outcome) == 0 ? outcome : ~0ULL;
}

static int leaf_vectors(void) {
    const u64 sentinel = 0xa5a5a5a5a5a5a5a5ULL;
    const u64 counts[] = {0, 1, 8};
    unsigned char field[8] __attribute__((aligned(8))) = {0, 0xff};
    for (unsigned value = 0; value < 256; ++value) {
        field[0] = (unsigned char)value;
        for (unsigned i = 0; i < sizeof(counts) / sizeof(counts[0]); ++i) {
            u64 result[] = {sentinel, sentinel, sentinel};
            const unsigned char *input = counts[i] ? field : (const unsigned char *)0;
            u64 status = quic_rd8(input, &counts[i], &result[1]);
            if (status != (counts[i] ? 0 : 2)) return 1;
            if (result[1] != (counts[i] ? value : sentinel)) return 2;
            if (result[0] != sentinel || result[2] != sentinel) return 3;
        }
    }
    return 0;
}

int run(void) {
    const int leaf = leaf_vectors();
    if (leaf) return leaf;

    enum { DECODE = 0x100 + 50, ILLEGAL = 0x100 + 47, MISSING = 0x100 + 109,
           VERSION = 0x100 + 70, CERT_REQUIRED = 0x100 + 116, PROTOCOL = 0x0a };
    struct parser_case {
        parser parse;
        unsigned len;
        u64 status;
        unsigned char bytes[64];
    };
    static const struct parser_case cases[] = {
        {quic_on_server_hello, 34, DECODE, {3, 3}},
        {quic_on_server_hello, 35, ILLEGAL, {3, 3, [34] = 1}},
        {quic_on_server_hello, 37, DECODE, {3, 3, [35] = 0x13, 1}},
        {quic_on_server_hello, 38, ILLEGAL, {3, 3, [35] = 0x13, 1, 1}},
        {quic_on_server_hello, 40, VERSION, {3, 3, [35] = 0x13, 1}},
        {request, 0, DECODE, {0}},
        {request, 1, DECODE, {1}},
        {request, 3, MISSING, {0, 0, 0}},
        {request, 4, ILLEGAL, {1, 0, 0, 0}},
        {quic_on_cert, 0, DECODE, {0}},
        {quic_on_cert, 1, ILLEGAL, {1}},
        {quic_on_cert, 4, CERT_REQUIRED, {0, 0, 0, 0}},
        {quic_on_client_hello, 34, DECODE, {3, 3}},
        {quic_on_client_hello, 35, PROTOCOL, {3, 3, [34] = 1}},
        {quic_on_client_hello, 39, DECODE, {3, 3, [36] = 2, 0x13, 1}},
        {quic_on_client_hello, 40, ILLEGAL, {3, 3, [36] = 2, 0x13, 1, 2}},
        {quic_on_client_hello, 40, DECODE, {3, 3, [36] = 2, 0x13, 1, 1}},
        {quic_on_client_hello, 41, ILLEGAL, {3, 3, [36] = 2, 0x13, 1, 1, 1}},
        {quic_on_client_hello, 47, DECODE, {3, 3, [36] = 2, 0x13, 1, 1, 0, 0, 4, 0, 0x2b, 0, 0}},
        {quic_on_client_hello, 48, DECODE, {3, 3, [36] = 2, 0x13, 1, 1, 0, 0, 5, 0, 0x2b, 0, 1, 2}},
    };
    static const struct {
        u64 len;
        u64 found;
        unsigned char bytes[12];
    } alpn_cases[] = {
        {2, 0, {0, 0}},
        {3, 0, {0, 1, 1}},
        {9, 1, {0, 7, 6, 'l', 'i', 'b', 'p', '2', 'p'}},
        {11, 1, {0, 9, 1, 'x', 6, 'l', 'i', 'b', 'p', '2', 'p'}},
        {11, 1, {0, 9, 6, 'l', 'i', 'b', 'p', '2', 'p', 1, 'x'}},
        {10, 0, {0, 8, 6, 'l', 'i', 'b', 'p', '2', 'p', 0}},
        {10, 0, {0, 8, 6, 'l', 'i', 'b', 'p', '2', 'p', 1}},
    };
    static unsigned char tls[8192] __attribute__((aligned(8)));
    for (unsigned offset = 0; offset < 8; ++offset) {
        unsigned char storage[72] __attribute__((aligned(8)));
        unsigned char *wire = storage + offset;
        for (unsigned i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
            const struct parser_case *test = &cases[i];
            for (unsigned j = 0; j < test->len; ++j) wire[j] = test->bytes[j];
            if (parse_with_tls(test->parse, wire, wire + test->len, tls) != test->status) return (int)(4 + i);
        }
        for (unsigned i = 0; i < sizeof(alpn_cases) / sizeof(alpn_cases[0]); ++i) {
            for (unsigned j = 0; j < alpn_cases[i].len; ++j) storage[j] = alpn_cases[i].bytes[j];
            u64 found = 0xa5a5a5a5a5a5a5a5ULL;
            if (quic_alpn_libp2p(storage, &alpn_cases[i].len, &found) != 0 ||
                found != alpn_cases[i].found) return (int)(4 + sizeof(cases) / sizeof(cases[0]) + i);
        }
    }
    return 0;
}

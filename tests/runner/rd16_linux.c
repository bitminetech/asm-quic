/* Expected values follow ETHLIB ByteOrder.ofBE and TLS vector encoding. */
typedef unsigned long long u64;
extern u64 quic_rd16(const unsigned char *, const u64 *, u64 *);
extern u64 quic_alpn_libp2p(const unsigned char *, const u64 *, u64 *);
extern u64 quic_sigalgs_ok(const unsigned char *, const u64 *, u64 *);

int run(void) {
    const u64 sentinel = 0xa5a5a5a5a5a5a5a5ULL;
    const u64 counts[] = {0, 1, 2, 8};
    unsigned char field[8] __attribute__((aligned(8)));
    for (unsigned value = 0; value < 65536; ++value) {
        field[0] = (unsigned char)(value >> 8);
        field[1] = (unsigned char)value;
        for (unsigned i = 0; i < sizeof(counts) / sizeof(counts[0]); ++i) {
            u64 result[] = {sentinel, sentinel, sentinel};
            const unsigned char *input = counts[i] ? field : (const unsigned char *)0;
            u64 status = quic_rd16(input, &counts[i], &result[1]);
            if (status != (counts[i] < 2 ? 2 : 0)) return 1;
            if (result[1] != (counts[i] < 2 ? sentinel : value)) return 2;
            if (result[0] != sentinel || result[2] != sentinel) return 3;
        }
    }

    const unsigned char alpn[] = {0, 7, 6, 'l', 'i', 'b', 'p', '2', 'p'};
    const unsigned char sigalgs[] = {0, 4, 8, 7, 4, 3};
    for (unsigned offset = 0; offset < 8; ++offset) {
        unsigned char storage[16] __attribute__((aligned(8)));
        unsigned char *wire = storage + offset;
        for (unsigned i = 0; i < sizeof(alpn); ++i) wire[i] = alpn[i];
        for (u64 n = 0; n <= sizeof(alpn); ++n) {
            u64 result[] = {sentinel, sentinel, sentinel};
            if (quic_alpn_libp2p(wire, &n, &result[1]) != 0 ||
                result[1] != (n == sizeof(alpn)) ||
                result[0] != sentinel || result[2] != sentinel) return 4;
        }
        for (unsigned i = 0; i < sizeof(sigalgs); ++i) wire[i] = sigalgs[i];
        for (u64 n = 0; n <= sizeof(sigalgs); ++n) {
            u64 found = sentinel;
            if (quic_sigalgs_ok(wire, &n, &found) != 0 || found != (n == sizeof(sigalgs))) return 5;
        }
        // A correctly sized vector ending with an incomplete scheme is rejected.
        wire[1] = 3;
        wire[2] = 4;
        wire[3] = 3;
        const u64 odd_length = 5;
        u64 found = sentinel;
        if (quic_sigalgs_ok(wire, &odd_length, &found) != 0 || found != 0) return 6;
    }
    return 0;
}

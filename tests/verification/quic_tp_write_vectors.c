/* RFC 9000 section 18. Check all 96 result bytes, guards and both inputs. */
typedef unsigned long long u64;
typedef unsigned char byte;
extern u64 quic_tp_write(const u64 *, const u64 *, byte *);
static _Alignas(8) byte buffer[112], expected[112];
static u64 cfg[24], original_cfg[24], conn[33], original_conn[33];

static unsigned put(unsigned i, u64 v) {
    unsigned n = v < 64 ? 1 : v < 16384 ? 2 : v < (1ULL << 30) ? 4 : 8;
    byte tag = n == 1 ? 0 : n == 2 ? 64 : n == 4 ? 128 : 192;
    for (unsigned j = n; j; --j) {
        expected[i + j - 1] = (byte)v;
        v >>= 8;
    }
    expected[i] |= tag;
    return i + n;
}

static unsigned integer(unsigned i, byte id, u64 value) {
    expected[i++] = id;
    unsigned end = put(i + 1, value);
    expected[i] = (byte)(end - i - 1);
    return end;
}

static int check(unsigned server, unsigned length, unsigned seed, unsigned fill) {
    static const u64 values[] = {0, 1, 63, 64, 16383, 16384, (1ULL << 30) - 1,
                                 1ULL << 30, (1ULL << 39) - 1};
    for (unsigned i = 0; i < 112; ++i) buffer[i] = expected[i] = (byte)(fill ^ i);
    for (unsigned i = 0; i < 24; ++i) cfg[i] = ~((u64)i + fill);
    for (unsigned i = 0; i < 33; ++i) conn[i] = (0x0102030405060708ULL + i) ^ fill;
    cfg[10] = values[seed % 9];
    cfg[13] = values[(seed + 1) % 9];
    cfg[14] = values[(seed + 2) % 9];
    cfg[15] = values[(seed + 3) % 9];
    if (seed == 8) cfg[13] = cfg[14] = cfg[15] = (1ULL << 60) - 1;
    if (seed == 9) cfg[10] = cfg[13] = cfg[14] = cfg[15] = (1ULL << 62) - 1;
    conn[2] = server;
    conn[29] = server ? length : ~0ULL;
    for (unsigned i = 0; i < 24; ++i) original_cfg[i] = cfg[i];
    for (unsigned i = 0; i < 33; ++i) original_conn[i] = conn[i];
    unsigned n = integer(16, 1, cfg[10]);
    n = integer(n, 3, 1452);
    n = integer(n, 4, cfg[13]);
    n = integer(n, 5, cfg[14]);
    n = integer(n, 6, cfg[14]);
    n = integer(n, 8, cfg[15]);
    expected[n++] = 12;
    expected[n++] = 0;
    expected[n++] = 15;
    expected[n++] = 8;
    for (unsigned i = 0; i < 8; ++i) expected[n++] = ((byte *)conn)[96 + i];
    if (server) {
        expected[n++] = 0;
        expected[n++] = (byte)length;
        for (unsigned i = 0; i < length; ++i) expected[n++] = ((byte *)conn)[240 + i];
    }
    if (n > 104) return 1;
    for (unsigned i = 0; i < 8; ++i) expected[8 + i] = (byte)((u64)(n - 16) >> (8 * i));
    if (quic_tp_write(cfg, conn, buffer + 8)) return 2;
#ifdef QUIC_TP_WRITE_LEAN
    _Static_assert(sizeof tp_write_lean == 440 * 96, "wrong Lean vector count");
    unsigned row = ((fill != 0) * 10 + seed) * 22 + (server ? length + 1 : 0);
    for (unsigned i = 0; i < 96; ++i) if (tp_write_lean[row][i] != buffer[8 + i]) return 6;
#endif
    for (unsigned i = 0; i < 112; ++i) if (expected[i] != buffer[i]) return 3;
    for (unsigned i = 0; i < 24; ++i) if (cfg[i] != original_cfg[i]) return 4;
    for (unsigned i = 0; i < 33; ++i) if (conn[i] != original_conn[i]) return 5;
    return 0;
}

int run(void) {
    for (unsigned fill = 0; fill <= 255; fill += 255)
        for (unsigned seed = 0; seed < 10; ++seed)
            for (unsigned kind = 0; kind <= 21; ++kind) {
                int rc = check(kind != 0, kind ? kind - 1 : 0, seed, fill);
                if (rc) return rc;
            }
    return 0;
}

/* Direct core-ABI vectors for the connection scheduling policy. */
#include <stdint.h>

typedef uint64_t word;
#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif

extern word CORE quic_conn_deadline(const word *, const word *, word *);

enum { CW = 2520 / 8, NW = 216 / 8 };
static word conn[CW], before[CW], node[NW], header[NW];

static word next(word *x) {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    return *x;
}

int run(void)
{
    static const unsigned fields[] = {2304, 2312, 2336, 2344, 2008, 1384};
    static const word edge[] = {0, 1, 999, 1000, (word)1 << 63, UINT64_MAX - 1, UINT64_MAX};
    word seed = 0x21fa41932074defbULL;
    for (unsigned i = 0; i < CW; ++i) conn[i] = next(&seed);
    for (unsigned i = 0; i < NW; ++i) node[i] = next(&seed);
    for (unsigned n = 0; n < 16384; ++n) {
        word slot[3] = {next(&seed), next(&seed), next(&seed)};
        word left = slot[0], right = slot[2];
        conn[1] = n % 7;
        conn[72 / 8] = (next(&seed) & ~(word)16) | (n & 16);
        conn[2328 / 8] = n < 1024 ? edge[n % 7] : next(&seed);
        node[104 / 8] = n < 1024 ? edge[(n / 7) % 7] : next(&seed);
        node[208 / 8] = n < 1024 ? edge[(n / 49) % 7] : next(&seed);
        if (n < 1024) slot[1] = edge[(n / 11) % 7];
        word want = slot[1];
        for (unsigned j = 0; j < 6; ++j) {
            word x = n < 1024 ? (j == n % 8 ? edge[(n / 8) % 7] : UINT64_MAX) : next(&seed);
            conn[fields[j] / 8] = x;
            if (conn[1] != 5 && x < want) want = x;
        }
        if (conn[1] == 5) {
            if (node[26] < want) want = node[26];
        } else if (!(conn[9] & 16)) {
            word handshake = conn[291] + node[13] * 1000;
            if (handshake < want) want = handshake;
        }
        for (unsigned i = 0; i < CW; ++i) before[i] = conn[i];
        for (unsigned i = 0; i < NW; ++i) header[i] = node[i];
        for (unsigned repeat = 0; repeat < 2; ++repeat) {
            if (quic_conn_deadline(conn, node, &slot[1]) || slot[1] != want) return 1;
            if (slot[0] != left || slot[2] != right) return 2;
            for (unsigned i = 0; i < CW; ++i) if (conn[i] != before[i]) return 3;
            for (unsigned i = 0; i < NW; ++i) if (node[i] != header[i]) return 4;
        }
    }
    return 0;
}

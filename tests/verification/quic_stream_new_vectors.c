#include "quic_stream_new_layout.h"

typedef unsigned long long Word;
enum { TABLE = ST_FIXED + 2 * C_SIZE, WIDTH = TABLE + 5 * S_SIZE + 32 };
static Word state[WIDTH / 8];
static Word expected[WIDTH / 8];
extern Word quic_stream_new(Word *, const Word *);

/* Use both owner slots, including a nonzero offset and generation wrap.
   Dirty every free slot body so the test can see incomplete clearing. */
static int create(unsigned n, unsigned mask, unsigned owner, unsigned local,
                  unsigned wrap)
{
    const Word base = ST_FIXED + owner * C_SIZE;
    const Word id = local ? ~0ULL : 41;
    const Word tag = local ? 0x8899aabbccddeeffULL : 0;
    Word request[] = {base, id, tag};
    Word head = ~0ULL;
    unsigned free = n;
    for (unsigned i = 0; i < WIDTH / 8; ++i)
        state[i] = 0;
    state[ST_SIZE / 8] = WIDTH;
    state[ST_CONN_OFF / 8] = ST_FIXED;
    state[ST_CONN_COUNT / 8] = 2;
    state[ST_STREAM_OFF / 8] = TABLE;
    state[ST_STREAM_COUNT / 8] = n;
    state[(ST_CONFIG + QUIC_CFG_STREAM_DATA) / 8] = 32769;
    state[(base + C_GEN) / 8] = 0x1f0e1d2c3ULL;
    state[(base + C_ROLE) / 8] = 0;
    state[(base + C_P_SD_LOCAL) / 8] = 4097;
    state[(base + C_P_SD_REMOTE) / 8] = 8195;
    for (unsigned j = n; j > 0; --j) {
        unsigned i = j - 1;
        unsigned slot = (TABLE + i * S_SIZE) / 8;
        if (mask & (1u << i)) {
            state[slot] = (1ULL << 32) + 1 + i;
            state[slot + S_CONN / 8] = owner;
            state[slot + S_CONN_GEN / 8] = 0xf0e1d2c3ULL;
            state[slot + S_ID / 8] = 4 * i + 1;
            state[slot + S_NEXT / 8] = head;
            head = i;
        } else {
            free = i;
            state[slot] = wrap ? 0xffffffffULL : 53;
            for (unsigned k = 1; k < S_SIZE / 8; ++k)
                state[slot + k] = 0xcccc0000dddd0000ULL + k;
        }
    }
    state[(base + C_STREAM_HEAD) / 8] = head;
    state[WIDTH / 8 - 1] = 0x12345678;
    for (unsigned i = 0; i < WIDTH / 8; ++i)
        expected[i] = state[i];
    if (free != n) {
        unsigned slot = (TABLE + free * S_SIZE) / 8;
        for (unsigned k = 0; k < S_SIZE / 8; ++k)
            expected[slot + k] = 0;
        expected[slot] = (1ULL << 32) + (wrap ? 0 : 54);
        expected[slot + S_CONN / 8] = owner;
        expected[slot + S_CONN_GEN / 8] = 0xf0e1d2c3ULL;
        expected[slot + S_NEXT / 8] = head;
        expected[slot + S_ID / 8] = id;
        expected[slot + S_TAG / 8] = tag;
        expected[slot + S_FLAGS / 8] = SF_TELL_OPEN | (local ? SF_LOCAL : 0);
        expected[slot + S_RX_FINAL / 8] = ~0ULL;
        expected[slot + S_RX_MAX / 8] = 32769;
        expected[slot + S_TX_MAX / 8] = local ? 8195 : 4097;
        expected[(base + C_STREAM_HEAD) / 8] = free;
    }
    if (quic_stream_new(state, request) != (free == n ? QUIC_BUFFER_TOO_SMALL : QUIC_OK))
        return 1;
    if (request[0] != base || request[1] != id || request[2] != tag)
        return 2;
    for (unsigned i = 0; i < WIDTH / 8; ++i)
        if (state[i] != expected[i])
            return 3;
    return 0;
}

int run(void)
{
    for (unsigned count = 0; count <= 5; ++count)
        for (unsigned mask = 0; mask < (1u << count); ++mask)
            for (unsigned flags = 0; flags < 8; ++flags) {
                int r = create(count, mask, flags & 1, (flags >> 1) & 1, flags >> 2);
                if (r)
                    return r;
            }
    return 0;
}

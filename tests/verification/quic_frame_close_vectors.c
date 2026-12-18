#include "quic_frame_close_layout.h"

typedef unsigned long long Word;
typedef unsigned char Byte;
extern Word quic_frame_close(const Word *, const Word *, Word *, const Word *);
static Word packet[8], snapshot[8], conn[C_SIZE / 8 + 2], expected[C_SIZE / 8 + 2];
#define SLOT(arr, off) ((arr)[1 + (off) / 8])

static void put(Byte *p, Word value, unsigned width)
{
    for (unsigned i = 0; i < (1U << width); ++i) {
        p[(1U << width) - i - 1] = (Byte)value;
        value >>= 8;
    }
    p[0] |= (Byte)(width << 6);
}

static int test(unsigned app, unsigned widths, unsigned state, unsigned mode)
{
    unsigned first = 3 + (widths & 7), pos = first;
    Word error = 0x3fffffffffffffffULL >> (64 - (8U << (app ? widths >> 2 & 3 : widths & 3)));
    Word length = mode == 5 ? 0 : mode == 6 ? 63 : 3;
    Word code[3] = {app ? 29 : error, app ? error : 17, length};
    Word now = state & 1 ? ~0ULL - 20 : 12345;
    for (unsigned i = 0; i < 8; ++i)
        packet[i] = 0x7777777777777777ULL;
    for (unsigned j = 0; j < 3; ++j) {
        unsigned width = widths >> (2 * j) & 3;
        put((Byte *)packet + pos, code[j], width);
        pos += 1U << width;
    }
    for (unsigned i = 0; i < 8; ++i)
        snapshot[i] = packet[i];
    unsigned end = pos + 4;
    if (mode <= 2) {
        end = first;
        for (unsigned j = 0; j <= mode; ++j)
            end += 1U << (widths >> (2 * j) & 3);
        --end;
    }
    if (mode == 3) end = pos + 2;
    if (mode == 4) end = pos + 3;
    if (mode == 5) end = pos;
    Word bounds[3] = {first, end, 28 + app};
    for (unsigned i = 0; i < C_SIZE / 8 + 2; ++i)
        conn[i] = 0x815a9a788d127777ULL ^ i;
    SLOT(conn, C_STATE) = state;
    SLOT(conn, C_RTT_SMOOTH) = 50000;
    SLOT(conn, C_RTT_VAR) = 3000;
    SLOT(conn, C_P_ACK_DELAY) = 5000;
    SLOT(conn, C_FLAGS) = CF_CLOSE_FRAME | 1;
    for (unsigned i = 0; i < C_SIZE / 8 + 2; ++i)
        expected[i] = conn[i];
    Word status = end >= pos + length ? 0 : 2;
    if (!status) {
        SLOT(expected, C_REASON) = QUIC_ERR_PEER;
        if (state < CS_DRAINING) {
            if (state != CS_CLOSING)
                SLOT(expected, C_ERROR) = error;
            SLOT(expected, C_STATE) = CS_DRAINING;
            SLOT(expected, C_FLAGS) = CF_GONE | 1;
            SLOT(expected, C_PTO_COUNT) = 0;
            SLOT(expected, C_CLOSE_AT) = state & 1 ? ~0ULL - 1 : now + 3 * 67000;
            SLOT(expected, C_LOSS_AT) = SLOT(expected, C_PING_AT) = ~0ULL;
        }
    }
    if (quic_frame_close(packet, bounds, conn + 1, &now) != status) return 1;
    if (bounds[0] != first || bounds[1] != end || bounds[2] != 28 + app ||
        now != (state & 1 ? ~0ULL - 20 : 12345)) return 2;
    for (unsigned i = 0; i < 8; ++i)
        if (snapshot[i] != packet[i]) return 3;
    for (unsigned i = 0; i < C_SIZE / 8 + 2; ++i)
        if (expected[i] != conn[i]) return 4;
    return 0;
}

int run(void)
{
    for (unsigned app = 0; app < 2; ++app)
        for (unsigned widths = 0; widths < 64; ++widths)
            for (unsigned state = 0; state < 6; ++state)
                for (unsigned mode = 0; mode < 8; ++mode) {
                    int r = test(app, widths, state, mode);
                    if (r) return r;
                }
    return 0;
}

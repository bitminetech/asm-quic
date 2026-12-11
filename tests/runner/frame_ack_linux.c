typedef unsigned long long u64;
typedef unsigned char u8;

#include "frame_ack_layout.h"

extern u64 quic_frame_ack(void *, const void *, const void *, void *, void *);

enum { CONN = 1536, RING = 6144, HISTORY = 6656, APP = 2, FIRST = 3 };
#define WORD(buffer, offset) ((buffer)[(offset) / sizeof(u64)])

static u64 state[1024];
static u64 packet[1776 / sizeof(u64)];
_Alignas(16) static u64 scratch[SC_ACK_WORK_SIZE / sizeof(u64)];
static u64 request[QFA_SIZE / sizeof(u64)];
static u64 result[QFA_RESULT_SIZE / sizeof(u64)];
static u8 *const wire = (u8 *)packet + FIRST;

static void setup(u64 largest, u64 exponent, u64 type) {
    for (unsigned i = 0; i < sizeof(state) / sizeof(u64); ++i) state[i] = 0;
    for (unsigned i = 0; i < sizeof(scratch) / sizeof(u64); ++i) scratch[i] = 0;
    WORD(scratch, 0) = sizeof(scratch);
    WORD(state, ST_SIZE) = sizeof(state);
    WORD(state, CONN + C_P_ACK_EXP) = exponent;
    WORD(state, CONN + C_SENT) = RING;
    WORD(state, CONN + C_SENT_CAP) = 1;
    WORD(state, CONN + C_SPACES + APP * SP_SIZE + SP_NEXT_PN) = largest + 1;
    WORD(state, CONN + C_SPACES + APP * SP_SIZE + SP_LARGEST_ACKED) = ~0ULL;
    WORD(state, RING + SR_SIZE + QPH_OFFSET) = HISTORY;
    WORD(state, RING + SR_SIZE + QPH_CAP) = 1;
    WORD(state, RING + SR_SIZE + QPH_COUNT) = 1;
    WORD(state, HISTORY + QPH_INFO) = APP;
    WORD(request, QFA_CONN) = CONN;
    WORD(request, QFA_SPACE) = APP;
    WORD(request, QFA_TYPE) = type;
    WORD(request, QFA_FIRST) = FIRST;
    WORD(result, QFA_NEXT) = ~0ULL;
    WORD(result, QFA_ERROR) = ~0ULL;
}

/* Reference encodings for the test inputs. */
static unsigned put(unsigned at, u64 value, unsigned width) {
    for (unsigned i = width; i != 0; --i) {
        wire[at + i - 1] = (u8)value;
        value >>= 8;
    }
    wire[at] |= width == 1 ? 0 : width == 2 ? 0x40 : width == 4 ? 0x80 : 0xc0;
    return at + width;
}

static int parse(unsigned length, u64 next, u64 error, u64 acknowledged) {
    WORD(request, QFA_END) = FIRST + length;
    if (quic_frame_ack(state, request, packet, scratch, result) != 0) return 1;
    if (WORD(result, QFA_NEXT) != next || WORD(result, QFA_ERROR) != error) return 2;
    if (WORD(state, CONN + C_SPACES + APP * SP_SIZE + SP_LARGEST_ACKED) != acknowledged) return 3;
    return 0;
}

static int fragmented(unsigned pairs, unsigned delayWidth, u64 encoded, u64 decoded) {
    u64 largest = (pairs - 1) * 2;
    setup(largest, 20, 2);
    unsigned n = put(0, largest, 2);
    n = put(n, encoded, delayWidth);
    n = put(n, pairs - 1, 2);
    n = put(n, 0, 1);
    for (unsigned i = 1; i < pairs; ++i) {
        n = put(n, 0, 1);
        n = put(n, 0, 1);
    }
    if (parse(n, FIRST + n, 0, largest)) return 1;
    for (unsigned i = 0; i < pairs; ++i) {
        u64 endpoint = largest - i * 2;
        if (WORD(scratch, SC_ACK_RANGES + 16 * i) != endpoint ||
            WORD(scratch, SC_ACK_RANGES + 16 * i + 8) != endpoint) return 2;
    }
    if (WORD(state, HISTORY + QPH_INFO) != (APP | QPH_ACKED)) return 3;
    if (WORD(scratch, SC_FRAME + 24) != decoded) return 4;
    return 0;
}

static int malformed(void) {
    setup(0, 0, 2);
    unsigned n = put(0, 1, 1);
    n = put(n, 0, 1);
    n = put(n, 0, 1);
    if (parse(n, FIRST + n, ERR_PROTOCOL, ~0ULL)) return 1;

    setup(0, 0, 2);
    n = put(0, 0, 1);
    n = put(n, 0, 1);
    n = put(n, 0, 1);
    n = put(n, 1, 1);
    if (parse(n, FIRST + n, ERR_FRAME_ENCODING, ~0ULL)) return 2;

    setup(1, 0, 2);
    n = put(0, 1, 1);
    n = put(n, 0, 1);
    n = put(n, 1, 1);
    n = put(n, 0, 1);
    n = put(n, 0, 1);
    n = put(n, 0, 1);
    if (parse(n, FIRST + n, ERR_FRAME_ENCODING, ~0ULL)) return 3;
    if (WORD(state, HISTORY + QPH_INFO) != APP) return 4;

    setup(3, 0, 3);
    n = put(0, 3, 1);
    n = put(n, 0, 1);
    n = put(n, 1, 1);
    n = put(n, 0, 1);
    n = put(n, 0, 1);
    n = put(n, 1, 1);
    n = put(n, 1, 1);
    n = put(n, 2, 2);
    n = put(n, 3, 4);
    for (unsigned i = 0; i < n; ++i) {
        if (parse(i, 0, ERR_FRAME_ENCODING, ~0ULL)) return 5;
    }
    if (WORD(state, HISTORY + QPH_INFO) != APP) return 6;
    put(n, 42, 1);
    if (parse(n + 1, FIRST + n, 0, 3)) return 7;
    if (WORD(state, HISTORY + QPH_INFO) != (APP | QPH_ACKED)) return 8;
    return 0;
}

int run(void) {
    int code = fragmented(65, 8, 1ULL << 44, ~0ULL);
    if (code) return 10 + code;
    code = fragmented(65, 8, (1ULL << 44) - 1, ~0ULL - ((1ULL << 20) - 1));
    if (code) return 20 + code;
    code = fragmented(750, 1, 1, 1ULL << 20);
    if (code) return 30 + code;
    code = malformed();
    if (code) return 40 + code;
    return 0;
}

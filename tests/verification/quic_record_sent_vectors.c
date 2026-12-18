#include "quic_record_sent_layout.h"

typedef unsigned long long Word;
enum { CONN = ST_FIXED, RING = CONN + C_SIZE + 32, SIZE = RING + 4 * SR_SIZE + 32,
       REQUEST = QRS_REFS + SR_MAX_FRAMES * 16 };
#define NONE (~0ULL)
#define AT(m, i) ((m)[(i) / 8])
#define FIELD(m, i) AT(m, CONN + (i))
static Word req[REQUEST / 8], original[REQUEST / 8], state[SIZE / 8], expected[SIZE / 8];
extern Word quic_record_sent(Word *, const Word *);

static int check(unsigned space, unsigned flags, unsigned count, unsigned used,
                 unsigned head, unsigned mode)
{
    Word now = 100000, bytes = 1200 + count, pn = (1ULL << 62) - 1 - head;
    unsigned record = RING + ((head + used) % 4) * SR_SIZE;
    unsigned selected = C_SPACES + space * SP_SIZE;
    for (unsigned i = 0; i < SIZE / 8; ++i)
        state[i] = i * 8 < RING ? 0 : 0x2acf1234bf244affULL ^ i;
    AT(state, ST_SIZE) = SIZE;
    AT(state, ST_NOW) = now;
    AT(state, ST_CONN_OFF) = CONN;
    AT(state, ST_CONN_COUNT) = 1;
    FIELD(state, C_STATE) = CS_ACTIVE;
    FIELD(state, C_ROLE) = mode == 2 || mode == 3;
    FIELD(state, C_FLAGS) = mode == 4 ? 0 : CF_CONFIRMED;
    if (mode == 3)
        FIELD(state, C_FLAGS) |= CF_VALIDATED;
    FIELD(state, C_RX_BYTES) = 400;
    FIELD(state, C_TX_BYTES) = 1200;
    FIELD(state, C_SENT) = RING;
    FIELD(state, C_SENT_HEAD) = head;
    FIELD(state, C_SENT_COUNT) = used;
    FIELD(state, C_SENT_CAP) = 4;
    FIELD(state, C_IN_FLIGHT) = 1200 * used;
    FIELD(state, C_RTT_SMOOTH) = 4000;
    FIELD(state, C_RTT_VAR) = 125;
    FIELD(state, C_P_ACK_DELAY) = 2000;
    FIELD(state, C_PTO_COUNT) = mode == 5 ? 65 : 1;
    FIELD(state, C_LOSS_AT) = 987654321;
    for (unsigned s = 0; s < 3; ++s) {
        unsigned base = C_SPACES + s * SP_SIZE;
        FIELD(state, base + SP_LOSS_TIME) = mode == 1 ? now + 100 - s : NONE;
        FIELD(state, base + SP_LARGEST_ACKED) = NONE;
        FIELD(state, base + SP_LAST_ELICIT) = NONE;
    }
    FIELD(state, selected + SP_ELICIT) = used;
    for (unsigned i = 0; i < REQUEST / 8; ++i)
        req[i] = 0x0123456789abcdefULL ^ (i << 19);
    AT(req, QRS_CONN) = CONN;
    AT(req, QRS_PN) = pn;
    AT(req, QRS_SPACE) = space;
    AT(req, QRS_FLAGS) = flags;
    AT(req, QRS_COUNT) = count;
    AT(req, QRS_BYTES) = bytes;
    for (unsigned i = 0; i < SIZE / 8; ++i)
        expected[i] = state[i];
    for (unsigned i = 0; i < REQUEST / 8; ++i)
        original[i] = req[i];
    ++FIELD(expected, C_SENT_COUNT);
    AT(expected, record + SR_PN) = pn;
    AT(expected, record + SR_TIME) = now;
    AT(expected, record + SR_INFO) = bytes | ((Word)space << 16) |
        ((Word)(flags | SRF_LIVE) << 24) | ((Word)count << 32);
    for (unsigned i = 0; i < 2 * count; ++i)
        AT(expected, record + SR_FRAMES + i * 8) = AT(req, QRS_REFS + i * 8);
    if (flags & SRF_FLIGHT)
        FIELD(expected, C_IN_FLIGHT) += bytes;
    if (flags & SRF_ELICIT) {
        ++FIELD(expected, selected + SP_ELICIT);
        FIELD(expected, selected + SP_LAST_ELICIT) = now;
        Word timer = now + (space == 2 ? 14000 : 10000);
        if (mode == 1)
            timer = now + 98;
        if (mode == 2 || (mode == 4 && space == 2))
            timer = NONE;
        if (mode == 5)
            timer = NONE - 1;
        FIELD(expected, C_LOSS_AT) = timer;
    }
    if (quic_record_sent(state, req) != QUIC_OK)
        return 1;
    for (unsigned i = 0; i < REQUEST / 8; ++i)
        if (req[i] != original[i])
            return 2;
    for (unsigned i = 0; i < SIZE / 8; ++i)
        if (state[i] != expected[i])
            return i * 8 == CONN + C_LOSS_AT ? 10 + mode : 3;
    return 0;
}

int run(void)
{
    for (unsigned space = 0; space < 3; ++space)
        for (unsigned flags = 0; flags <= 6; flags += 2)
            for (unsigned n = 0; n <= SR_MAX_FRAMES; ++n)
                for (unsigned used = 0; used < 4; ++used)
                    for (unsigned head = 0; head < 4; ++head)
                        for (unsigned mode = 0; mode < 6; ++mode) {
                            int result = check(space, flags, n, used, head, mode);
                            if (result)
                                return result;
                        }
    return 0;
}

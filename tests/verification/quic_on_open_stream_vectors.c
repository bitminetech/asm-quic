#include "quic_on_open_stream_layout.h"

typedef unsigned long long Word;
enum { TABLE = ST_FIXED + 2 * C_SIZE, HEAP = (TABLE + 3 * S_SIZE + 63) & ~63,
       WIDTH = HEAP + 256, WORDS = WIDTH / 8 };
static Word state[WORDS], expected[WORDS];
extern Word quic_on_open_stream(const Word *, Word *, Word *);

/* Existing pending streams are linked newest first. The first free slot
   can precede or follow them in memory. Compare every byte, including
   the unused action tail and unrelated state after an exhausted append. */
static int check(unsigned mask, unsigned role, unsigned credit, unsigned mode,
                 unsigned room, unsigned owner)
{
    const Word base = ST_FIXED + owner * C_SIZE;
    Word handle = (57ULL << 32) | owner;
    const Word tag = 0x971e0c233908166bULL;
    const Word none = ~0ULL;
    const unsigned prefix = owner ? 16 : 0;
    const unsigned used = 24 + prefix;
    const unsigned extent = used + room;
    Word event[] = {32, QUIC_EVENT_OPEN_STREAM, handle, tag};
    Word actions[12], want[12];
    unsigned slot = 3;
    for (unsigned j = 0; j < WORDS; ++j)
        state[j] = 0;
    state[ST_VERSION / 8] = QUIC_VERSION;
    state[ST_SIZE / 8] = WIDTH;
    state[ST_HEAP_OFF / 8] = HEAP;
    state[ST_CONN_OFF / 8] = ST_FIXED;
    state[ST_CONN_COUNT / 8] = 2;
    state[ST_STREAM_OFF / 8] = TABLE;
    state[ST_STREAM_COUNT / 8] = 3;
    state[(ST_CONFIG + QUIC_CFG_STREAM_DATA) / 8] = 913;
    state[(base + C_GEN) / 8] = (1ULL << 32) + 57;
    state[(base + C_STATE) / 8] = mode == 1 ? 1 : CS_ACTIVE;
    state[(base + C_ROLE) / 8] = role;
    state[(base + C_P_STREAMS) / 8] = credit + 4;
    state[(base + C_LOCAL_OPEN) / 8] = 4;
    state[(base + C_P_SD_REMOTE) / 8] = 181;
    if (mode == 2)
        handle ^= 1ULL << 32;
    if (mode == 3)
        handle = none;
    if (mode == 4)
        state[(base + C_GEN) / 8] = 57;
    event[2] = handle;
    Word head = none;
    for (unsigned i = 0; i < 3; ++i) {
        unsigned at = (TABLE + i * S_SIZE) / 8;
        if (mask & (1u << i)) {
            state[at] = (1ULL << 32) + 8 + i;
            state[at + S_CONN / 8] = owner;
            state[at + S_CONN_GEN / 8] = 57;
            state[at + S_NEXT / 8] = head;
            state[at + S_ID / 8] = i == 1 ? 4 + role : none;
            state[at + S_FLAGS / 8] = SF_LOCAL | SF_TELL_OPEN;
            head = i;
        } else {
            if (slot == 3)
                slot = i;
            state[at] = 0xffffffff;
            for (unsigned j = 1; j < S_SIZE / 8; ++j)
                state[at + j] = 0xfeedface11223344ULL;
        }
    }
    state[(base + C_STREAM_HEAD) / 8] = head;
    for (unsigned j = 0; j < 12; ++j)
        actions[j] = 0xababababababababULL;
    actions[0] = extent;
    actions[1] = 24;
    actions[2] = prefix;
    for (unsigned j = 0; j < 12; ++j)
        want[j] = actions[j];
    for (unsigned j = 0; j < WORDS; ++j)
        expected[j] = state[j];
    Word status = QUIC_OK;
    if (!mode && slot < 3) {
        unsigned at = (TABLE + slot * S_SIZE) / 8;
        for (unsigned j = 0; j < S_SIZE / 8; ++j)
            expected[at + j] = 0;
        expected[at] = 1ULL << 32;
        expected[at + S_CONN / 8] = owner;
        expected[at + S_CONN_GEN / 8] = 57;
        expected[at + S_NEXT / 8] = head;
        expected[at + S_TAG / 8] = tag;
        expected[at + S_ID / 8] = none;
        expected[at + S_FLAGS / 8] = SF_LOCAL | SF_TELL_OPEN;
        expected[at + S_RX_FINAL / 8] = none;
        expected[at + S_TX_MAX / 8] = 181;
        expected[at + S_RX_MAX / 8] = 913;
        expected[(base + C_STREAM_HEAD) / 8] = slot;
        unsigned assigned = 0;
        for (unsigned j = 0; j < 4 && assigned < credit; ++j) {
            unsigned k = j == 3 ? slot : j;
            if (j < 3 && !(mask & (1u << j)))
                continue;
            unsigned id = (TABLE + k * S_SIZE + S_ID) / 8;
            if (expected[id] == none)
                expected[id] = 4 * (4 + assigned++) + role;
        }
        expected[(base + C_LOCAL_OPEN) / 8] = 4 + assigned;
    } else if (room < QUIC_ACT_OPENED_SIZE) {
        status = QUIC_BUFFER_TOO_SMALL;
    } else {
        unsigned start = used / 8;
        want[2] += QUIC_ACT_OPENED_SIZE;
        want[start] = QUIC_ACT_OPENED_SIZE;
        want[start + 1] = QUIC_ACTION_STREAM_OPENED;
        want[start + 2] = 0;
        want[start + 3] = handle;
        want[start + 4] = tag;
    }
    if (quic_on_open_stream(event, state, actions) != status)
        return 1;
    if (event[0] != 32 || event[1] != QUIC_EVENT_OPEN_STREAM ||
        event[2] != handle || event[3] != tag)
        return 2;
    for (unsigned j = 0; j < WORDS; ++j)
        if (expected[j] != state[j])
            return 3;
    for (unsigned j = 0; j < 12; ++j)
        if (want[j] != actions[j])
            return 4;
    return 0;
}

int run(void)
{
    for (unsigned mask = 0; mask < 8; ++mask)
        for (unsigned role = 0; role < 2; ++role)
            for (unsigned credit = 0; credit <= 3; ++credit)
                for (unsigned mode = 0; mode < 5; ++mode)
                    for (unsigned space = 0; space < 3; ++space)
                        for (unsigned owner = 0; owner < 2; ++owner) {
                            int r = check(mask, role, credit, mode, 32 + space * 8, owner);
                            if (r)
                                return r;
                        }
    return 0;
}

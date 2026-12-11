#include "quic_app_pending_layout.h"

typedef unsigned long long word;

extern word quic_app_pending(const word *state, const word *offset,
                             const word *mode, word *pending);

enum { CONNECTION = 4096, TABLE = 8192, APP_KEYS = C_SPACES + SPACE_APP * SP_SIZE + SP_FLAGS };

static word state[(TABLE + 3 * S_SIZE) / 8];
static word before[sizeof state / sizeof *state];

#define FIELD(base, offset) (state[((base) + (offset)) / 8])
#define CONN(offset) FIELD(CONNECTION, offset)
#define STREAM(slot, offset) FIELD(TABLE + (slot) * S_SIZE, offset)
#define NONE (~0ULL)
#define COUNT(array) (sizeof(array) / sizeof(*(array)))

static int check(word mode, word want)
{
    word output[3] = {123, NONE, 456};
    word offset = CONNECTION;
    const word input_mode = mode;
    for (unsigned i = 0; i < COUNT(state); i++) {
        before[i] = state[i];
    }
    if (quic_app_pending(state, &offset, &mode, output + 1) != 0 ||
        output[1] != want || output[0] != 123 || output[2] != 456 ||
        offset != CONNECTION || mode != input_mode) {
        return 0;
    }
    for (unsigned i = 0; i < COUNT(state); i++) {
        if (state[i] != before[i]) {
            return 0;
        }
    }
    return 1;
}

#define EXPECT(strict, heuristic) do { \
    if (!check(1ULL << 63, (strict)) || !check(0, (heuristic))) return __LINE__; \
} while (0)

int run(void)
{
    const word controls[] = {CF_DONE_FRAME, CF_MAX_DATA, CF_MAX_STREAMS, CF_PING, CF_CHALLENGE};

    FIELD(0, ST_STREAM_OFF) = TABLE;
    CONN(C_STATE) = CS_ACTIVE;
    CONN(APP_KEYS) = SPF_TX;
    CONN(C_RETIRE_SEQ) = NONE;
    CONN(C_STREAM_HEAD) = NONE;
    EXPECT(0, 0);
    for (unsigned i = 0; i < COUNT(controls); i++) {
        CONN(C_FLAGS) = controls[i];
        EXPECT(1, 1);
    }
    CONN(APP_KEYS) = SPF_TX | SPF_DISCARDED;
    EXPECT(0, 1);
    CONN(APP_KEYS) = SPF_PROBE;
    EXPECT(0, 1);
    CONN(APP_KEYS) = SPF_TX | SPF_PROBE;
    CONN(C_STATE) = CS_HANDSHAKE;
    EXPECT(0, 1);
    CONN(C_STATE) = CS_CLOSING;
    EXPECT(0, 1);
    CONN(C_STATE) = CS_ACTIVE;
    CONN(C_FLAGS) = 0;
    EXPECT(0, 0);
    CONN(C_RETIRE_SEQ) = 0;
    EXPECT(1, 1);
    CONN(C_RETIRE_SEQ) = NONE;

    CONN(C_STREAM_HEAD) = 2;
    STREAM(2, S_NEXT) = 0;
    STREAM(2, S_ID) = NONE;
    STREAM(2, S_FLAGS) = SF_RESET_SEND;
    STREAM(0, S_NEXT) = 1;
    STREAM(0, S_ID) = 0;
    STREAM(0, S_FLAGS) = SF_MSD | SF_RX_DONE;
    STREAM(1, S_NEXT) = NONE;
    STREAM(1, S_ID) = 4;
    EXPECT(0, 1);
    STREAM(0, S_FLAGS) = 0;
    EXPECT(0, 0);
    STREAM(1, S_FLAGS) = SF_MSD;
    EXPECT(1, 1);
    STREAM(1, S_FLAGS) = SF_STOP_SEND | SF_RESET;
    EXPECT(1, 1);
    STREAM(1, S_FLAGS) = SF_RESET_SEND | SF_RESET;
    EXPECT(1, 1);

    STREAM(1, S_FLAGS) = SF_RESET | SF_FIN_LOST;
    STREAM(1, S_NLOST) = 1;
    STREAM(1, S_WRITTEN) = 9;
    EXPECT(0, 1);
    STREAM(1, S_FLAGS) = SF_FIN_LOST;
    EXPECT(1, 1);
    STREAM(1, S_NLOST) = 256;
    EXPECT(0, 1);
    STREAM(1, S_NLOST) = 0;
    STREAM(1, S_WRITTEN) = 0;
    EXPECT(1, 1);
    STREAM(1, S_FLAGS) = SF_FIN_WANT;
    EXPECT(1, 1);
    STREAM(1, S_FLAGS) = SF_FIN_SENT | SF_FIN_WANT;
    EXPECT(0, 0);

    STREAM(1, S_FLAGS) = SF_FIN_WANT;
    STREAM(1, S_SENT) = 7;
    STREAM(1, S_WRITTEN) = 9;
    STREAM(1, S_TX_MAX) = 8;
    CONN(C_TX_SENT) = 7;
    CONN(C_TX_MAX) = 7;
    EXPECT(0, 1);
    CONN(C_TX_MAX) = 8;
    EXPECT(1, 1);
    STREAM(1, S_TX_MAX) = 7;
    EXPECT(0, 1);
    STREAM(1, S_TX_MAX) = 6;
    EXPECT(0, 1);
    STREAM(1, S_SENT) = 9;
    EXPECT(1, 1);
    return 0;
}

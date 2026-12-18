#include "quic_on_stream_write_layout.h"

typedef unsigned long long Word;
typedef unsigned char Byte;
enum { SLOT = ST_FIXED + C_SIZE, HEAP = SLOT + S_SIZE, SIZE = HEAP + 128,
       HEAD = HEAP + HB_HEADER, TAIL = HEAD + 64 };
#define NONE (~0ULL)
#define LIMIT ((1ULL << 62) - 1)
#define AT(m, i) ((m)[(i) / 8])
static Word event[10], original[10], state[SIZE / 8], expected[SIZE / 8];
extern Word quic_on_stream_write(const Word *, Word *);

static int check(unsigned mode, unsigned prior, unsigned full, unsigned edge,
                 unsigned cap, unsigned n)
{
    Word flags = SF_LOCAL | (mode == 1 ? SF_FIN_WANT : mode == 2 ? SF_RESET :
                             mode == 3 ? SF_RX_DONE : 0);
    Word handle = 57ULL << 32;
    Word written = edge ? LIMIT - (edge == 1 ? n : 1) : 103;
    Word used = prior ? 7 : 0;
    Word bound = cap == 0 ? 64 : cap == 1 ? used + n + !n : used + 1;
    for (unsigned i = 0; i < SIZE / 8; ++i)
        state[i] = 0;
    AT(state, ST_SIZE) = SIZE;
    AT(state, ST_CONFIG + QUIC_CFG_STREAM_QUEUE) = bound;
    AT(state, ST_CONN_OFF) = ST_FIXED;
    AT(state, ST_CONN_COUNT) = 1;
    AT(state, ST_FIXED + C_GEN) = (1ULL << 32) + 51;
    AT(state, ST_FIXED + C_STREAM_HEAD) = mode == 6 ? NONE : 0;
    AT(state, ST_STREAM_OFF) = SLOT;
    AT(state, ST_STREAM_COUNT) = 1;
    AT(state, SLOT + S_GEN) = (mode == 6 ? 0 : 1ULL << 32) + 57;
    AT(state, SLOT + S_CONN_GEN) = 51;
    AT(state, SLOT + S_NEXT) = NONE;
    AT(state, SLOT + S_RX_FINAL) = NONE;
    AT(state, SLOT + S_FLAGS) = flags;
    AT(state, SLOT + S_APP_CODE) = 0x88776655;
    AT(state, SLOT + S_WRITTEN) = written;
    AT(state, SLOT + S_SENT) = written - used;
    AT(state, SLOT + S_ACKED) = written - used;
    AT(state, SLOT + S_Q_BASE) = written - used;
    AT(state, ST_HEAP_OFF) = HEAP;
    AT(state, ST_HEAP_SIZE) = 128;
    AT(state, ST_HEAP_USED) = full ? 128 : 64;
    for (unsigned i = 0; i < 64; ++i)
        AT(state, ST_HEAP_FREE + i * 8) = NONE;
    AT(state, HEAP + HB_ORDER) = 6;
    if (prior) {
        AT(state, SLOT + S_Q_HEAD) = HEAD;
        AT(state, SLOT + S_Q_TAIL) = HEAD;
        AT(state, HEAD + Q_LEN) = used;
        AT(state, HEAD + Q_DATA) = 0xdecafbad;
    }
    AT(state, HEAP + 64 + HB_ORDER) = 6;
    if (!full) {
        AT(state, HEAP + 64 + HB_ORDER) |= 1ULL << 32;
        AT(state, ST_HEAP_FREE + 6 * 8) = 64;
        AT(state, HEAP + 64 + HB_NEXT) = NONE;
        AT(state, HEAP + 64 + HB_PREV) = NONE;
    }
    for (unsigned i = 0; i < 4; ++i)
        AT(state, TAIL + Q_DATA + 8 * i) = 0x9a9a9a9a9a9a9a9aULL;
    event[0] = QUIC_EV_WRITE_DATA + ((n + 7) & ~7U);
    event[1] = QUIC_EVENT_STREAM_WRITE;
    event[2] = mode == 4 ? handle ^ (1ULL << 32) : mode == 5 ? NONE : handle;
    event[3] = n;
    for (unsigned i = 4; i < 10; ++i)
        event[i] = 0xabcd102304050607ULL * i;
    for (unsigned i = 0; i < 10; ++i)
        original[i] = event[i];
    for (unsigned i = 0; i < SIZE / 8; ++i)
        expected[i] = state[i];

    if ((mode == 0 || mode == 3) && n) {
        if (written + n > LIMIT || used + n > bound || full || n > 32) {
            Word reset = flags | SF_RESET | SF_RESET_SEND | SF_TOLD_RESET;
            if (!(flags & SF_RX_DONE))
                reset |= SF_RX_DONE | SF_STOP_SEND;
            AT(expected, SLOT + S_FLAGS) = reset & ~(Word)(SF_TELL_RESET | SF_TELL_FIN);
            AT(expected, SLOT + S_APP_CODE) = 0;
            if (prior) {
                /* Releasing the old chunk also merges a free upper buddy. */
                AT(expected, SLOT + S_Q_HEAD) = 0;
                AT(expected, SLOT + S_Q_TAIL) = 0;
                AT(expected, ST_HEAP_USED) -= 64;
                AT(expected, HEAP + 64 + HB_ORDER) = 6;
                AT(expected, ST_HEAP_FREE + 6 * 8) = NONE;
                AT(expected, ST_HEAP_FREE + (full ? 6 : 7) * 8) = 0;
                AT(expected, HEAP + HB_ORDER) = (1ULL << 32) + (full ? 6 : 7);
                AT(expected, HEAP + HB_NEXT) = NONE;
                AT(expected, HEAP + HB_PREV) = NONE;
            }
        } else {
            AT(expected, ST_HEAP_USED) += 64;
            AT(expected, ST_HEAP_FREE + 6 * 8) = NONE;
            AT(expected, HEAP + 64 + HB_ORDER) = 6;
            AT(expected, TAIL + Q_NEXT) = 0;
            AT(expected, TAIL + Q_LEN) = n;
            for (unsigned i = 0; i < n; ++i)
                ((Byte *)expected)[TAIL + Q_DATA + i] = ((Byte *)event)[QUIC_EV_WRITE_DATA + i];
            AT(expected, prior ? HEAD + Q_NEXT : SLOT + S_Q_HEAD) = TAIL;
            AT(expected, SLOT + S_Q_TAIL) = TAIL;
            AT(expected, SLOT + S_WRITTEN) += n;
        }
    }
    if (quic_on_stream_write(event, state) != QUIC_OK)
        return 1;
    for (unsigned i = 0; i < 10; ++i)
        if (event[i] != original[i])
            return 2;
    for (unsigned i = 0; i < SIZE / 8; ++i)
        if (state[i] != expected[i])
            return i * 8 < HEAP ? 3 : 4;
    return 0;
}

int run(void)
{
    static const unsigned lengths[] = {0, 1, 2, 7, 8, 9, 31, 32, 33, 40};
    for (unsigned mode = 0; mode < 7; ++mode)
        for (unsigned prior = 0; prior < 2; ++prior)
            for (unsigned full = 0; full < 2; ++full)
                for (unsigned edge = 0; edge < 3; ++edge)
                    for (unsigned cap = 0; cap < 3; ++cap)
                        for (unsigned i = 0; i < sizeof lengths / sizeof *lengths; ++i) {
                            int result = check(mode, prior, full, edge, cap, lengths[i]);
                            if (result)
                                return result;
                        }
    return 0;
}

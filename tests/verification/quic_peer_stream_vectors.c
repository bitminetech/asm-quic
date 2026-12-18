#include "quic_peer_stream_layout.h"

typedef unsigned long long Word;
enum { TABLE = ST_FIXED + 2 * C_SIZE, WIDTH = TABLE + 5 * S_SIZE + 32 };
static Word state[WIDTH / 8], expected[WIDTH / 8];
extern Word quic_peer_stream(Word *, const Word *, Word *);
extern Word quic_on_max_stream_data(Word *, const Word *, Word *);
extern Word quic_on_stop_sending(Word *, const Word *, Word *);
extern Word quic_on_reset_stream(Word *, const Word *, Word *);

enum Operation { Lookup, RaiseLimit, Stop, Reset };

static int check(unsigned role, unsigned owner, unsigned mask, Word id,
                 enum Operation op, Word value)
{
    const Word base = ST_FIXED + owner * C_SIZE;
    Word request[] = {base, id}, frame[] = {base, id, value}, result[] = {15, 17, 19, 21};
    Word reset[] = {base, id, (1ULL << 62) - 1 - id, value, 1};
    Word head = ~0ULL, offset = 0, error = 0, number = id >> 2;
    for (unsigned i = 0; i < WIDTH / 8; ++i)
        state[i] = 0;
    state[ST_SIZE / 8] = WIDTH;
    state[ST_CONN_OFF / 8] = ST_FIXED;
    state[ST_CONN_COUNT / 8] = 2;
    state[ST_STREAM_OFF / 8] = TABLE;
    state[ST_STREAM_COUNT / 8] = 5;
    state[(ST_CONFIG + QUIC_CFG_STREAM_DATA) / 8] = 32769;
    state[(base + C_GEN) / 8] = 0x1f0e1d2c3ULL;
    state[(base + C_ROLE) / 8] = role;
    state[(base + C_LOCAL_OPEN) / 8] = 5;
    state[(base + C_PEER_OPEN) / 8] = 5;
    state[(base + C_PEER_MAX) / 8] = 9;
    state[(base + C_P_SD_LOCAL) / 8] = 4097;
    state[(base + C_P_SD_REMOTE) / 8] = 8195;
    if (op == Reset) {
        state[(base + C_RX_SEEN) / 8] = 128;
        state[(base + C_RX_DONE) / 8] = 64;
        state[(base + C_RX_MAX) / 8] = 128 + (owner ? 8 : 32769);
    }
    for (unsigned i = 0; i < 5; ++i) {
        unsigned slot = (TABLE + i * S_SIZE) / 8;
        if (mask & (1u << i)) {
            Word live = 4 * i + (i & 1);
            state[slot] = (1ULL << 32) + 1 + i;
            state[slot + S_CONN / 8] = owner;
            state[slot + S_CONN_GEN / 8] = 0xf0e1d2c3ULL;
            state[slot + S_ID / 8] = live;
            state[slot + S_NEXT / 8] = head;
            state[slot + S_TX_MAX / 8] = 4097;
            if (op == Stop) {
                state[slot + S_FLAGS / 8] = (role ? SF_RESET : 0) |
                    (owner ? SF_TOLD_RESET : 0) | (i & 1 ? SF_RX_DONE : 0);
                state[slot + S_RESET_CODE / 8] = 17;
                state[slot + S_APP_CODE / 8] = 19;
            }
            if (op == Reset) {
                state[slot + S_FLAGS / 8] = i == 4 ? SF_RX_DONE : i == 2 ? SF_TELL_FIN : 0;
                state[slot + S_RX_DONE / 8] = i == 4 ? 16 : 3;
                state[slot + S_RX_SEEN / 8] = i == 4 ? 16 : 8;
                state[slot + S_RX_FINAL / 8] = i == 2 || i == 4 ? 16 : ~0ULL;
                state[slot + S_RX_MAX / 8] = 32;
                state[slot + S_RESET_CODE / 8] = 31;
            }
            head = i;
            if (id == live)
                offset = TABLE + i * S_SIZE;
        } else {
            state[slot] = i & 1 ? 0xffffffffULL : 53;
            for (unsigned k = 1; k < S_SIZE / 8; ++k)
                state[slot + k] = 0xcccc0000dddd0000ULL + k;
        }
    }
    state[(base + C_STREAM_HEAD) / 8] = head;
    state[WIDTH / 8 - 1] = 0x12345678;
    for (unsigned i = 0; i < WIDTH / 8; ++i)
        expected[i] = state[i];

    if (id & 2)
        error = ERR_STREAM_LIMIT;
    else if ((id & 1) == role) {
        if (number >= 5)
            error = ERR_STREAM_STATE;
    } else if (number >= 9)
        error = ERR_STREAM_LIMIT;
    else {
        unsigned free = 0;
        for (unsigned j = 5; j <= number; ++j) {
            while (mask & (1u << free))
                ++free;
            if (free == 5) {
                error = ERR_INTERNAL;
                break;
            }
            unsigned slot = (TABLE + free * S_SIZE) / 8;
            for (unsigned k = 0; k < S_SIZE / 8; ++k)
                expected[slot + k] = 0;
            expected[slot] = (1ULL << 32) + (free & 1 ? 0 : 54);
            expected[slot + S_CONN / 8] = owner;
            expected[slot + S_CONN_GEN / 8] = 0xf0e1d2c3ULL;
            expected[slot + S_NEXT / 8] = head;
            expected[slot + S_ID / 8] = 4 * j + (1 - role);
            expected[slot + S_FLAGS / 8] = SF_TELL_OPEN;
            expected[slot + S_RX_FINAL / 8] = ~0ULL;
            expected[slot + S_RX_MAX / 8] = 32769;
            expected[slot + S_TX_MAX / 8] = 4097;
            expected[(base + C_STREAM_HEAD) / 8] = free;
            expected[(base + C_PEER_OPEN) / 8] = j + 1;
            if (j == number)
                offset = TABLE + free * S_SIZE;
            head = free++;
        }
    }
    if (offset != 0) {
        Word *s = expected + offset / 8;
        if (op == Reset && !(s[S_FLAGS / 8] & SF_RX_DONE)) {
            Word *c = expected + base / 8;
            Word final = s[S_RX_FINAL / 8], seen = s[S_RX_SEEN / 8];
            if ((final != ~0ULL && final != value) || value < seen)
                error = ERR_FINAL_SIZE;
            else if (value > s[S_RX_MAX / 8] ||
                     value - seen > c[C_RX_MAX / 8] - c[C_RX_SEEN / 8])
                error = ERR_FLOW_CONTROL;
            else {
                c[C_RX_SEEN / 8] += value - seen;
                c[C_RX_DONE / 8] += value - s[S_RX_DONE / 8];
                s[S_RX_FINAL / 8] = s[S_RX_SEEN / 8] = s[S_RX_DONE / 8] = value;
                s[S_RESET_CODE / 8] = (1ULL << 62) - 1 - id;
                s[S_FLAGS / 8] = (s[S_FLAGS / 8] & ~SF_TELL_FIN) | SF_TELL_RESET | SF_RX_DONE;
            }
        }
        if (op == RaiseLimit && value > s[S_TX_MAX / 8])
            s[S_TX_MAX / 8] = value;
        if (op == Stop && !(s[S_FLAGS / 8] & SF_RESET)) {
            s[S_RESET_CODE / 8] = value;
            s[S_APP_CODE / 8] = value;
            s[S_FLAGS / 8] |= SF_RESET | SF_RESET_SEND;
            if (!(s[S_FLAGS / 8] & SF_TOLD_RESET))
                s[S_FLAGS / 8] |= SF_TELL_RESET;
        }
    }
    Word status = op == Lookup ? quic_peer_stream(state, request, result + 1)
        : op == RaiseLimit ? quic_on_max_stream_data(state, frame, result + 1)
        : op == Reset ? quic_on_reset_stream(state, reset, result + 1)
        : quic_on_stop_sending(state, frame, result + 1);
    if (status != 0)
        return 1;
    if (request[0] != base || request[1] != id || result[0] != 15 || result[3] != 21)
        return 2;
    if (frame[0] != base || frame[1] != id || frame[2] != value)
        return 5;
    if (reset[0] != base || reset[1] != id || reset[2] != (1ULL << 62) - 1 - id ||
        reset[3] != value || reset[4] != 1)
        return 6;
    if (result[1] != error || result[2] != offset)
        return 3;
    for (unsigned i = 0; i < WIDTH / 8; ++i)
        if (state[i] != expected[i])
            return 4;
    return 0;
}

int run(void)
{
    for (unsigned options = 0; options < 128; ++options)
        for (unsigned i = 0; i < 44; ++i) {
            Word id = i < 40 ? i : (1ULL << 62) - 44 + i;
            int r = check(options & 1, (options >> 1) & 1, options >> 2, id, Lookup, 0);
            if (r)
                return r;
            static const Word limits[] = {0, 4096, 4097, 4098, (1ULL << 62) - 1};
            for (unsigned j = 0; j < sizeof limits / sizeof limits[0]; ++j) {
                r = check(options & 1, (options >> 1) & 1, options >> 2, id,
                          RaiseLimit, limits[j]);
                if (r)
                    return 10 + r;
            }
            r = check(options & 1, (options >> 1) & 1, options >> 2, id,
                      Stop, (1ULL << 62) - 1 - id);
            if (r)
                return 20 + r;
            static const Word sizes[] = {0, 7, 8, 9, 16, 17, 32, 33, 32769, 32770, (1ULL << 62) - 1};
            for (unsigned j = 0; j < sizeof sizes / sizeof sizes[0]; ++j) {
                r = check(options & 1, (options >> 1) & 1, options >> 2, id, Reset, sizes[j]);
                if (r)
                    return 30 + r;
            }
        }
    return 0;
}

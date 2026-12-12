typedef unsigned long long word;
extern void quic_stream_acked(word *, word, word, word);

enum {
    flags = 48 / 8,
    written = 96 / 8,
    frontier = 112 / 8,
    lost_count = 128 / 8,
    lost = 136 / 8,
    ack_count = 200 / 8,
    ack = 208 / 8,
    rx_head = 304 / 8,
    slot_words = 352 / 8,
    fin_sent = 32,
    fin_acked = 64,
    fin_lost = 128
};

static const word metadata = 0x554433221100ff00ULL;
static const word fin_bit = 1ULL << 63;

static void setup(word stream[slot_words], word origin) {
    stream[written] = origin + 120;
    stream[frontier] = origin;
    stream[ack_count] = metadata | 6;
    stream[rx_head] = 0x1112233445566778ULL;
    for (unsigned i = 0; i < 6; ++i) {
        stream[ack + 2 * i] = origin + 16 + 16 * i;
        stream[ack + 2 * i + 1] = origin + 19 + 16 * i;
    }
}

static unsigned check_position(word origin, unsigned position) {
    word stream[slot_words] = {0};
    setup(stream, origin);
    word incoming = origin + 8 + 16 * position;
    word omitted = position == 6 ? incoming : stream[ack + 10];

    quic_stream_acked(stream, incoming, 3, position == 6);

    if (stream[frontier] != origin || stream[lost_count] != 1 ||
        stream[lost] != omitted || stream[lost + 1] != omitted + 3)
        return 1;
    word expected_header = metadata | 6 | (position == 6 ? fin_bit : 0);
    if (stream[ack_count] != expected_header ||
        stream[flags] != (position == 6 ? fin_sent : 0) ||
        stream[rx_head] != 0x1112233445566778ULL)
        return 2;
    for (unsigned i = 0; i < 6; ++i) {
        word expected = i == position ? incoming : origin + 16 + 16 * (i - (i > position));
        if (stream[ack + 2 * i] != expected || stream[ack + 2 * i + 1] != expected + 3)
            return 3;
    }
    return 0;
}

static unsigned check_contiguous(word origin) {
    word stream[slot_words] = {0};
    setup(stream, origin);
    quic_stream_acked(stream, origin, 12, 0);
    if (stream[frontier] != origin + 12 || stream[ack_count] != (metadata | 6) ||
        stream[lost_count] != 0 || stream[ack + 10] != origin + 96)
        return 4;

    quic_stream_acked(stream, origin + 12, 4, 0);
    if (stream[frontier] != origin + 19 || stream[ack_count] != (metadata | 5) ||
        stream[lost_count] != 0 || stream[ack] != origin + 32)
        return 5;
    return 0;
}

static unsigned check_widened_loss(void) {
    word stream[slot_words] = {0};
    setup(stream, 0);
    stream[lost_count] = 4;
    for (unsigned i = 0; i < 4; ++i) {
        stream[lost + 2 * i] = 112 + 8 * i;
        stream[lost + 2 * i + 1] = 114 + 8 * i;
    }
    quic_stream_acked(stream, 8, 3, 0);
    if (stream[ack_count] != (metadata | 6) || stream[frontier] != 0 ||
        stream[lost_count] != 1 || stream[lost] != 96 || stream[lost + 1] != 138)
        return 6;
    for (unsigned i = 0; i < 6; ++i) {
        word start = i == 0 ? 8 : 16 * i;
        if (stream[ack + 2 * i] != start || stream[ack + 2 * i + 1] != start + 3)
            return 7;
    }
    return 0;
}

int run(void) {
    const word origins[] = {0, (1ULL << 63) - 32, 1ULL << 63, ~0ULL - 128};
    for (unsigned i = 0; i < sizeof origins / sizeof *origins; ++i) {
        for (unsigned position = 0; position <= 6; ++position) {
            unsigned result = check_position(origins[i], position);
            if (result)
                return (int)result;
        }
        unsigned result = check_contiguous(origins[i]);
        if (result)
            return (int)result;
    }
    return (int)check_widened_loss();
}
#ifndef __APPLE__
void *memset(void *p, int c, __SIZE_TYPE__ size) {
    volatile unsigned char *out=p;
    for (__SIZE_TYPE__ i=0; i<size; i++) out[i]=(unsigned char)c;
    return p;
}
#endif
#ifdef __APPLE__
int main(void) { return run(); }
#endif

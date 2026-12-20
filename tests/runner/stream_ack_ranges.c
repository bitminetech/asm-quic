typedef unsigned long long word;
extern word quic_stream_acked(word *, const word *);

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

/* The offset is nonzero and the caller's request is a distinct read-only
 * value. Supply a live slot and an empty send queue with a free buddy arena. */
static unsigned acknowledge(word stream[slot_words], word start, word length, word fin) {
    enum { slot = 1536, heap = 4352, extent = heap + 4096, n = extent / 8 };
    word guarded[n + 2] = {0}, before[n + 2];
    word *state = guarded + 1;
    word req[] = {0x1122334455667788ULL, slot, start, length, fin, ~0ULL};
    guarded[0] = ~0ULL;
    guarded[n+1] = 0xbbaa88776655ULL;
    state[0] = extent;
    state[928/8] = slot;
    state[936/8] = 8;
    state[944/8] = heap;
    state[952/8] = 4096;
    for (unsigned j = 0; j < 64; ++j)
        state[968/8+j] = j == 12 ? 0 : ~0ULL;
    state[heap/8] = (1ULL << 32) | 12;
    state[heap/8+1] = state[heap/8+2] = ~0ULL;
    for (unsigned i = 0; i < slot_words; ++i)
        state[slot/8+i] = stream[i];
    state[slot/8] = (1ULL << 32) | 1;
    for (unsigned i = 0; i < n + 2; ++i)
        before[i] = guarded[i];
    if (quic_stream_acked(state, req + 1) || req[0] != 0x1122334455667788ULL ||
        req[1] != slot || req[2] != start || req[3] != length || req[4] != fin || req[5] != ~0ULL)
        return 1;
    for (unsigned i = 0; i < n + 2; ++i)
        if ((i < 1 + slot/8 || i >= 1 + slot/8 + slot_words) && before[i] != guarded[i])
            return 2;
    for (unsigned i = 0; i < slot_words; ++i)
        stream[i] = state[slot/8+i];
    return 0;
}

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

    if (acknowledge(stream, incoming, 3, position == 6)) return 8;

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
    if (acknowledge(stream, origin, 12, 0)) return 8;
    if (stream[frontier] != origin + 12 || stream[ack_count] != (metadata | 6) ||
        stream[lost_count] != 0 || stream[ack + 10] != origin + 96)
        return 4;

    if (acknowledge(stream, origin + 12, 4, 0)) return 8;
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
    if (acknowledge(stream, 8, 3, 0)) return 8;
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

extern word quic_ref_lost(word *, const word *);
extern word quic_stream_lost(word *, const word *);
extern word quic_ref_acked(word *, const word *);
extern word quic_record_gone(word *, const word *);

/* Compare the dispatcher and the sent-ring caller with the stream operation
 * on a second arena. Check every byte, including both frame references,
 * the caller's request, packet accounting and the arena guard words. */
static int check_dispatch(unsigned tag, unsigned lookup, unsigned fin, unsigned space) {
    enum { conn = 1480, table = 4000, slot = table + 352, heap = slot + 352,
           extent = heap + 4096, record = heap + 16, ref = record + 24, n = extent / 8 };
    word guard[n+2] = {0}, copy[n+2], original[n+2];
    word *s = guard+1, *want = copy+1;
    word offset[] = {~0ULL,ref,~0ULL};
    word request[] = {conn,record,1};
    word index = lookup == 1 ? 2 : lookup == 2 ? 0xffffffffULL : 1;
    const word sequences[] = {0, 0xffffffffULL, 1ULL << 32, (1ULL << 62)-1, 0x123456789abcdefULL};
    word sequence = sequences[lookup];
    word start = (1ULL << 48) - 19;
    word length = fin ? 0xffff : 19;
    word stream_request[] = {slot,start,length,fin};
    guard[0] = guard[n+1] = 0x341289abULL;
    s[0] = extent;
    s[912/8] = conn;
    s[920/8] = 1;
    s[928/8] = table;
    s[936/8] = 2;
    s[944/8] = heap;
    s[952/8] = s[960/8] = 4096;
    for (unsigned j = 0; j < 64; ++j) s[968/8+j] = ~0ULL;
    s[heap/8] = 12;
    s[slot/8] = (lookup == 3 ? 0 : 1ULL << 32) | 0x89ab1234ULL;
    s[slot/8+flags] = tag == 7 ? 2048 : 0;
    s[slot/8+written] = start + length;
    s[slot/8+frontier] = start;
    s[record/8+2] = (2ULL << 32) | (7ULL << 24) | (space << 16) | 1240;
    s[ref/8] = (index << 32) | ((lookup == 4 ? 0x1235ULL : 0x1234ULL) << 16)
        | ((0xfeULL | fin) << 8) | tag;
    s[ref/8+1] = tag == 9 ? sequence : (length << 48) | start;
    s[ref/8+2] = 1; /* CRYPTO has no ACK action. */
    s[(conn+2224)/8] = fin ? 1280 : 100;
    unsigned counter = (conn+344+space*496+488)/8;
    s[counter] = fin;
    for (unsigned j = 0; j < n+2; ++j) original[j] = copy[j] = guard[j];
    if (lookup == 0 && tag == 2 && quic_stream_acked(want,stream_request)) return 20;
    if (lookup == 0 && tag == 7) want[slot/8+flags] |= 64;
    if (quic_ref_acked(s,offset+1) || offset[0] != ~0ULL || offset[1] != ref ||
        offset[2] != ~0ULL) return 21;
    for (unsigned j = 0; j < n+2; ++j) {
        if (guard[j] != copy[j]) return 22;
        guard[j] = original[j];
    }
    want[record/8+2] &= ~(1ULL << 24);
    want[(conn+2224)/8] = fin ? 40 : 0;
    want[counter] = 0;
    if (quic_record_gone(s,request) || request[0] != conn || request[1] != record ||
        request[2] != 1) return 23;
    for (unsigned j = 0; j < n+2; ++j) if (guard[j] != copy[j]) return 24;
    /* Repeat as a loss. The second reference schedules MAX_DATA, so the
     * caller has to preserve the connection and advance the frame offset. */
    for (unsigned j = 0; j < n+2; ++j) guard[j] = original[j];
    request[2] = 0;
    word loss[] = {~0ULL,ref,conn,space,~0ULL};
    unsigned pn = (conn+344+space*496)/8;
    s[pn] = lookup == 1 ? 4 : 0;
    s[pn+384/8] = lookup == 2 ? start - 1 : start + 1;
    s[ref/8+2] = 3;
    s[(conn+72)/8] = 0x8000000000000000ULL;
    s[(conn+224)/8] = ~0ULL;
    for (unsigned j = 0; j < n+2; ++j) original[j] = copy[j] = guard[j];
    if (tag == 1 && !(want[pn] & 4) && start < want[pn+384/8])
        want[pn+384/8] = start;
    if (tag == 3) want[(conn+72)/8] |= 128;
    if (tag == 5) want[(conn+72)/8] |= 256;
    if (tag == 6) want[(conn+72)/8] |= 64;
    if (tag == 9) want[(conn+224)/8] = sequence;
    if (lookup == 0) {
        word range[] = {start,start+length,fin};
        if (tag == 2 && quic_stream_lost(want+slot/8,range)) return 25;
        if (tag == 4) want[slot/8+flags] |= 4096;
        if (tag == 7) want[slot/8+flags] |= 512;
        if (tag == 8) want[slot/8+flags] |= 1024;
    }
    if (quic_ref_lost(s,loss+1) || loss[0] != ~0ULL || loss[1] != ref ||
        loss[2] != conn || loss[3] != space || loss[4] != ~0ULL) return 26;
    for (unsigned j = 0; j < n+2; ++j) {
        if (guard[j] != copy[j]) return 27;
        guard[j] = original[j];
    }
    want[record/8+2] &= ~(1ULL << 24);
    want[(conn+2224)/8] = fin ? 40 : 0;
    want[counter] = 0;
    want[(conn+72)/8] |= 128;
    if (quic_record_gone(s,request) || request[0] != conn || request[1] != record ||
        request[2] != 0) return 28;
    for (unsigned j = 0; j < n+2; ++j) if (guard[j] != copy[j]) return 29;
    return 0;
}

static int dispatch_vectors(void) {
    for (unsigned tag = 0; tag < 256; ++tag)
        for (unsigned lookup = 0; lookup < 5; ++lookup)
            for (unsigned fin = 0; fin < 2; ++fin)
                for (unsigned space = 0; space < 3; ++space) {
                    int result = check_dispatch(tag, lookup, fin, space);
                    if (result) return result;
                }
    return 0;
}

int run(void) {
    int dispatch = dispatch_vectors();
    if (dispatch) return dispatch;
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
    word stream[slot_words] = {0};
    stream[flags] = 2048; /* SF_RESET */
    stream[ack_count] = metadata;
    if (acknowledge(stream, 0, 5, 1) || stream[flags] != 2048 ||
        stream[ack_count] != metadata || stream[frontier] != 0)
        return 9;
    stream[flags] = 0;
    if (acknowledge(stream, 0, 0, 1) || stream[flags] != (fin_sent | fin_acked) ||
        stream[ack_count] != (metadata | fin_bit) || stream[frontier] != 0)
        return 10;
    return (int)check_widened_loss();
}
#ifndef __APPLE__
void *memcpy(void *dst, const void *src, __SIZE_TYPE__ n) {
    volatile unsigned char *out = dst;
    const unsigned char *in = src;
    for (__SIZE_TYPE__ i = 0; i < n; ++i) out[i] = in[i];
    return dst;
}
void *memset(void *p, int c, __SIZE_TYPE__ size) {
    volatile unsigned char *out=p;
    for (__SIZE_TYPE__ i=0; i<size; i++) out[i]=(unsigned char)c;
    return p;
}
#endif
#ifdef __APPLE__
int main(void) { return run(); }
#endif

/* RFC 9000 section 19.3. Compare the entire fixed packet and both inputs. */
typedef unsigned long long u64;
typedef unsigned char byte;
extern u64 quic_ack_frame(const u64 *, const u64 *, byte *, u64 *);
static _Alignas(8) byte packet[1184], expected[1184];
static u64 space[62], prior[62];

static unsigned put(unsigned i, u64 v) {
    unsigned n = v < 64 ? 1 : v < 16384 ? 2 : v < (1ULL << 30) ? 4 : 8;
    byte tag = n == 1 ? 0 : n == 2 ? 64 : n == 4 ? 128 : 192;
    for (unsigned j = n; j; --j) {
        expected[i + j - 1] = (byte)v;
        v >>= 8;
    }
    expected[i] |= tag;
    return i + n;
}

static int check(unsigned room, unsigned id, u64 now, u64 recv, unsigned count, u64 top) {
    unsigned start = 1184 - room;
    u64 req[3] = {start, now, id}, next = ~0ULL;
    for (unsigned i = 0; i < 1184; ++i) packet[i] = expected[i] = (byte)(i + now);
    for (unsigned i = 0; i < 62; ++i) space[i] = ~((u64)i);
    space[4] = recv;
    space[9] = count;
    u64 hi = top;
    for (unsigned i = 0; i < count; ++i) {
        u64 lo = hi / 2;
        space[10 + i * 2] = lo;
        space[11 + i * 2] = hi;
        hi = lo / 2;
    }
    for (unsigned i = 0; i < 62; ++i) prior[i] = space[i];
    unsigned end = 0;
    if (room >= 40) {
        unsigned fit = (room - 32) / 16 + 1;
        unsigned kept = count < fit ? count : fit;
        u64 delay = id == 2 && now > recv ? (now - recv) / 8 : 0;
        expected[start] = 2;
        end = put(start + 1, top);
        end = put(end, delay < 1073741824 ? delay : 1073741823);
        end = put(end, kept - 1);
        for (unsigned i = 0; i < kept; ++i) {
            u64 lo = space[10 + 2 * i], largest = space[11 + 2 * i];
            if (i) end = put(end, space[8 + 2 * i] - largest - 2);
            end = put(end, largest - lo);
        }
    }
    if (quic_ack_frame(space, req, packet, &next) || next != end) return 1;
    if (req[0] != start || req[1] != now || req[2] != id) return 2;
    for (unsigned i = 0; i < 62; ++i) if (prior[i] != space[i]) return 3;
    for (unsigned i = 0; i < 1184; ++i) if (packet[i] != expected[i]) return 4;
    return 0;
}

int run(void) {
    const u64 values[] = {0, 63, 64, 16383, 16384, 1073741823, 1073741824, (1ULL << 62) - 1};
    for (unsigned i = 0; i < 8; ++i) {
        int rc = check(40 + i, 2, values[i] * 8, 0, 1, values[i]);
        if (rc) return rc;
    }
    for (unsigned id = 0; id < 3; ++id)
        for (unsigned room = 0; room <= 224; ++room) {
            int rc = check(room, id, ~0ULL, 0, 12, (1ULL << 62) - 1);
            if (rc) return rc + 4;
        }
    return check(1184, 2, 99, 100, 12, (1ULL << 62) - 1);
}

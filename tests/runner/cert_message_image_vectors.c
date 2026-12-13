typedef unsigned long long word;
typedef unsigned char byte;

extern word quic_cert_message(const byte *, const word *, byte *, word *);

enum { CERT_ROOM = 512, PACKET_ROOM = 560 };
static byte __attribute__((aligned(8))) source[CERT_ROOM];
static byte __attribute__((aligned(8))) packet[PACKET_ROOM];

static byte source_byte(unsigned i)
{
    return (byte)(31 + 173 * i + (i >> 7));
}

static byte previous_byte(unsigned i, unsigned seed)
{
    return (byte)(seed + 37 * i);
}

static int one(word count, word source_extent, word offset, word packet_extent,
               word expected, unsigned seed)
{
    word request[] = {count, source_extent, offset, packet_extent};
    word written[] = {0x11, 0x1122334455667700ULL + seed, 0x33};
    word status;
    unsigned i;

    for (i = 0; i < PACKET_ROOM; ++i)
        packet[i] = previous_byte(i, seed);
    status = quic_cert_message(source, request, packet, written + 1);
    if (status != expected)
        return 1;
    if (written[0] != 0x11 || written[2] != 0x33 || request[0] != count ||
        request[1] != source_extent || request[2] != offset || request[3] != packet_extent)
        return 2;
    if (written[1] != (expected ? 0x1122334455667700ULL + seed : 13 + count))
        return 3;
    for (i = 0; i < CERT_ROOM; ++i)
        if (source[i] != source_byte(i))
            return 4;
    for (i = 0; i < PACKET_ROOM; ++i) {
        byte want = previous_byte(i, seed);
        if (!expected && i >= offset && i < offset + 13 + count) {
            unsigned j = i - (unsigned)offset;
            const byte head[] = {11, 0, (byte)((count + 9) >> 8), (byte)(count + 9),
                0, 0, (byte)((count + 5) >> 8), (byte)(count + 5),
                0, (byte)(count >> 8), (byte)count};
            want = j < sizeof(head) ? head[j] :
                   j < sizeof(head) + count ? source_byte(j - sizeof(head)) : 0;
        }
        if (packet[i] != want)
            return 5;
    }
    return 0;
}

int run(void)
{
    unsigned i, n, shift;

    for (i = 0; i < CERT_ROOM; ++i)
        source[i] = source_byte(i);
    for (n = 1; n <= CERT_ROOM; ++n)
        for (shift = 0; shift < 8; ++shift) {
            word offset = 8 + shift;
            word exact = offset + n + 13;
            if (one(n, n, offset, exact, 0, 0x11) ||
                one(n, CERT_ROOM, offset, PACKET_ROOM, 0, 0xee) ||
                one(n, n - 1, offset, exact, 2, 0x99) ||
                one(n, CERT_ROOM, offset, exact - 1, 1, 0x88))
                return 10;
        }
    if (one(0, 0, 0, PACKET_ROOM, 2, 1) ||
        one(CERT_ROOM + 1, CERT_ROOM, 0, PACKET_ROOM, 2, 2) ||
        one(~0ULL, CERT_ROOM, 0, PACKET_ROOM, 2, 3) ||
        one(1, 1, 1, 0, 2, 4) ||
        one(1, 1, ~0ULL, PACKET_ROOM, 2, 5) ||
        one(1, 1, PACKET_ROOM, PACKET_ROOM, 1, 6) ||
        one(1, 1, 0, 0, 1, 7) ||
        one(1, 1, 0, 14, 0, 8))
        return 20;
    return 0;
}

#ifdef __APPLE__
int main(void) { return run(); }
#endif

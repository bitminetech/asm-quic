/* Check the explicit internal ring-tidy ABI against a linked quic.o. */
typedef unsigned long long word;
typedef unsigned char byte;

extern word quic_ring_tidy(word metadata[3], const byte *records);

static _Alignas(8) byte records[128 * 131071];

static int verify(word capacity, word head, word count, word live_slot,
                  word result_head, word result_count)
{
    word metadata[5] = {0x0123456789abcdefULL, capacity, head, count, 0xfedcba9876543210ULL};
    for (word i = 0; i < capacity; ++i) {
        for (word b = 0; b < 128; ++b)
            records[128 * i + b] = (byte)(i + b);
        records[128 * i + 19] = (byte)(0xfe | (i == live_slot));
    }
    if (quic_ring_tidy(metadata + 1, records) != 0 ||
        metadata[0] != 0x0123456789abcdefULL ||
        metadata[1] != capacity || metadata[2] != result_head ||
        metadata[3] != result_count || metadata[4] != 0xfedcba9876543210ULL)
        return 1;
    for (word i = 0; i < capacity; ++i) {
        for (word b = 0; b < 128; ++b) {
            byte expected = (byte)(i + b);
            if (b == 19)
                expected = (byte)(0xfe | (i == live_slot));
            if (records[128 * i + b] != expected)
                return 2;
        }
    }
    return 0;
}

int run(void)
{
    if (verify(1, 0, 0, 0, 0, 0)) return 1;
    if (verify(1, 0, 1, 0, 0, 1)) return 2;
    if (verify(1, 0, 1, 1, 0, 0)) return 3;
    if (verify(8, 6, 5, 0, 0, 3)) return 4;
    if (verify(8, 6, 2, 0, 0, 0)) return 5;
    if (verify(8, 6, 5, 8, 3, 0)) return 6;
    if (verify(131071, 131070, 131071, 131071, 131070, 0)) return 7;
    return 0;
}

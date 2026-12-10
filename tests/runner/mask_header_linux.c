typedef unsigned long long u64;
typedef unsigned char byte;

extern u64 quic_mask_header(void *state, const u64 *width, const void *mask);

/* RFC 9001 §5.4.1 applied per byte, with sentinel bytes in padding and adjacent storage. */
int run(void) {
    for (u64 width = 1; width <= 4; width++) {
        for (unsigned first = 0; first < 256; first++) {
            for (unsigned seed = 0; seed < 256; seed++) {
                _Alignas(8) byte state[24] = {0};
                _Alignas(8) byte mask[8] = {0};
                byte expected[24] = {0};
                for (unsigned i = 0; i < 24; i++)
                    expected[i] = state[i] = (byte)(seed + 37 * i);
                state[8] = (byte)first;
                for (unsigned i = 0; i < 8; i++)
                    mask[i] = (byte)(seed + 91 * i);
                expected[8] = (byte)(first ^ (mask[0] & ((first & 128) ? 15 : 31)));
                for (unsigned i = 1; i <= width; i++)
                    expected[8 + i] ^= mask[i];
                u64 given_width = width;
                if (quic_mask_header(state + 8, &given_width, mask) != 0 || given_width != width)
                    return 1;
                for (unsigned i = 0; i < 24; i++)
                    if (state[i] != expected[i]) return 2;
                for (unsigned i = 0; i < 8; i++)
                    if (mask[i] != (byte)(seed + 91 * i)) return 3;
            }
        }
    }
    return 0;
}

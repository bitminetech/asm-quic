/* The encoder chooses each width independently, including overlong forms. */
#include <stdint.h>

typedef uint64_t word;
extern word quic_v3(const uint8_t *packet, const word *bounds, word *out);

static _Alignas(8) uint8_t packet[40], original[40];

int run(void)
{
    static const word samples[] = {
        0, 1, 63, 64, 16383, 1ULL << 30, (1ULL << 62) - 1, 0x0123456789abcdefULL
    };
    for (unsigned widths = 0; widths < 64; ++widths)
    for (unsigned first = 0; first < 8; ++first)
    for (unsigned seed = 0; seed < 8; ++seed) {
        word want[3];
        unsigned end = first;
        for (unsigned i = 0; i < 40; ++i) packet[i] = (uint8_t)(i + 37 * seed);
        for (unsigned i = 0; i < 3; ++i) {
            unsigned tag = (widths >> (2 * i)) & 3;
            unsigned n = 1u << tag;
            word mask = (1ULL << (n * 8 - 2)) - 1;
            word value = samples[(seed + i) & 7] & mask;
            want[i] = value;
            for (unsigned j = 0; j < n; ++j) {
                packet[end+n-1-j] = (uint8_t)value;
                value >>= 8;
            }
            packet[end] |= (uint8_t)(tag << 6);
            end += n;
        }
        for (unsigned i = 0; i < 40; ++i) original[i] = packet[i];
        for (unsigned len = 0; len <= 25; ++len) {
            word bounds[] = {first, first + len};
            word fill = samples[(seed + len) & 7];
            word out[] = {9, fill, ~fill, fill, ~fill, 19};
            word status = quic_v3(packet, bounds, out + 1);
            if (bounds[0] != first || bounds[1] != first + len) return 1;
            if (out[0] != 9 || out[5] != 19) return 2;
            for (unsigned i = 0; i < 40; ++i)
                if (packet[i] != original[i]) return 3;
            if (first + len < end) {
                if (status != 2) return 4;
            } else {
                if (status || out[4] != end) return 5;
                for (unsigned i = 0; i < 3; ++i)
                    if (want[i] != out[1+i]) return 6;
            }
        }
    }
    return 0;
}

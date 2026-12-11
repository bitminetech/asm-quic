#include <stdint.h>

extern uint64_t quic_zero(uint8_t *dst, const uint64_t *count);

int run(void) {
    static const uint64_t counts[] = {
        0, 1, 2, 7, 8, 9, 15, 16, 17, 23, 24, 25, 63, 64, 65,
        255, 256, 257, 511, 512, 513, 1023, 1024, 1025,
    };
    _Alignas(8) uint8_t destination[1280];
    _Alignas(8) uint64_t count_words[3] = {0x12345678, 0, 0x87654321};
    if (quic_zero((uint8_t *)0, &count_words[1]) != 0)
        return 1;

    for (unsigned i = 0; i < sizeof counts / sizeof counts[0]; ++i) {
        for (unsigned slot = 1; slot <= 8; ++slot) {
            unsigned start = slot * 8;
            unsigned stop = start + counts[i];
            for (unsigned j = 0; j < sizeof destination; ++j)
                destination[j] = (uint8_t)(j % 251 + 1);
            count_words[1] = counts[i];
            if (quic_zero(destination + start, &count_words[1]) != 0)
                return 2;
            if (count_words[0] != 0x12345678 || count_words[1] != counts[i] ||
                count_words[2] != 0x87654321)
                return 3;
            for (unsigned j = 0; j < sizeof destination; ++j) {
                uint8_t expected = start <= j && j < stop ? 0 : (uint8_t)(j % 251 + 1);
                if (destination[j] != expected)
                    return 4;
            }
        }
    }
    return 0;
}

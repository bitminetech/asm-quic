#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t quic_copy(uint8_t *dst, const uint8_t *src, const uint64_t *count);

int main(void) {
    static const uint64_t counts[] = {
        0, 1, 2, 7, 8, 9, 15, 16, 17, 23, 24, 25, 63, 64, 65, 255, 256, 257, 511, 512,
    };
    _Alignas(8) uint8_t source[584], destination[584], expected[584], before[584];
    uint64_t empty = 0;
    if (quic_copy(NULL, NULL, &empty) != 0)
        return 1;

    unsigned cases = 1;
    for (size_t index = 0; index < sizeof counts / sizeof *counts; ++index) {
        for (size_t from = 0; from < 8; ++from) {
            for (size_t to = 0; to < 8; ++to) {
                uint64_t count = counts[index];
                for (size_t i = 0; i < sizeof source; ++i)
                    source[i] = (uint8_t)(i * 73 + (i >> 2) + count);
                memcpy(before, source, sizeof source);
                memset(destination, 0xa5, sizeof destination);
                memset(expected, 0xa5, sizeof expected);
                memcpy(expected + to * 8 + 8, before + from * 8 + 8, (size_t)count);
                uint64_t status = quic_copy(destination + to * 8 + 8, source + from * 8 + 8, &count);
                if (status || count != counts[index] ||
                    memcmp(destination, expected, sizeof destination) ||
                    memcmp(source, before, sizeof source)) {
                    fprintf(stderr, "quic_copy failed for size %zu, source slot %zu, destination slot %zu\n",
                            (size_t)counts[index], from, to);
                    return 1;
                }
                ++cases;
            }
        }
    }
    printf("PASS quic_copy, %u vectors\n", cases);
    return 0;
}

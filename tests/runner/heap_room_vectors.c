/* All allowed orders, independent old result bytes and guarded input/output. */
#include <stdint.h>

extern uint64_t quic_heap_room(const uint32_t *order, uint64_t *room);

int run(void) {
    const uint64_t guard = UINT64_C(0x87654321abcdef01);
    for (uint32_t n = 6; n <= 40; ++n) {
        uint64_t expected = (UINT64_C(1) << n) - 16;
        for (uint32_t i = 0; i < 256; ++i) {
            uint32_t input[] = {~i, n, i, ~n};
            uint64_t result[] = {guard, i * UINT64_C(0x0101010101010101), ~guard};
            if (quic_heap_room(input + 1, result + 1) || result[1] != expected)
                return 1;
            if (result[0] != guard || result[2] != ~guard ||
                input[0] != ~i || input[1] != n || input[2] != i || input[3] != ~n)
                return 2;
        }
    }
    return 0;
}

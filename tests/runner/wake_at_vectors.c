/* Deadline cases derived from unsigned ordering and the all-ones NONE sentinel. */
#include <stdint.h>

extern uint64_t quic_wake_at(const uint64_t *time, uint64_t *wake);

int run(void) {
    static const struct {
        uint64_t time, wake, expected;
    } cases[] = {
        {UINT64_MAX, UINT64_MAX, UINT64_MAX},
        {UINT64_MAX, 1, 1},
        {0, UINT64_MAX, 0},
        {17, 17, 17},
        {16, 17, 16},
        {18, 17, 17},
        {UINT64_C(0x8000000000000000), 1, 1},
        {1, UINT64_C(0x8000000000000000), 1},
        {UINT64_MAX - 1, UINT64_MAX, UINT64_MAX - 1},
        {UINT64_MAX - 2, UINT64_MAX - 1, UINT64_MAX - 2},
    };
    for (unsigned i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
        uint64_t time = cases[i].time;
        uint64_t frame[] = {UINT64_C(0x77616b655f6c6566), cases[i].wake,
                            UINT64_C(0x77616b655f726967)};
        uint64_t status = quic_wake_at(&time, &frame[1]);
        if (status != 0 || time != cases[i].time || frame[1] != cases[i].expected ||
            frame[0] != UINT64_C(0x77616b655f6c6566) ||
            frame[2] != UINT64_C(0x77616b655f726967))
            return i + 1;
    }
    return 0;
}

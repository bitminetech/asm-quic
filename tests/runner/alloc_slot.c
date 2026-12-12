#include <stdint.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t quic_alloc_slot(uint64_t *, const uint64_t *,
                                const uint64_t *, uint64_t *);

enum { max_slots = 6, max_stride_words = 2520 / 8, words = max_slots * max_stride_words + 2 };

static uint64_t actual[words], expected[words];

static int check(uint64_t stride, uint64_t count, unsigned free_mask, uint32_t generation)
{
    static const uint64_t guard = UINT64_C(0x8e38180de1113337);
    uint64_t inputs[] = { guard, count, stride, guard };
    uint64_t output[] = { guard, guard, guard };
    uint64_t step = stride / 8;
    uint64_t first = count;

    for (unsigned i = 0; i < words; ++i)
        expected[i] = actual[i] = guard ^ (UINT64_C(0x1111111111111111) * i);

    for (unsigned i = 0; i < count; ++i) {
        int vacant = (free_mask >> i) & 1;
        uint32_t occupied = vacant ? 0 : (UINT32_C(0x80000000) | i);
        expected[1 + i * step] = actual[1 + i * step] = ((uint64_t)occupied << 32) | generation;
        if (vacant && first == count)
            first = i;
    }

    if (first < count) {
        expected[1 + first * step] = (UINT64_C(1) << 32) | (uint32_t)(generation + 1);
        for (uint64_t i = 1; i < step; ++i)
            expected[1 + first * step + i] = 0;
    }

    if (quic_alloc_slot(actual + 1, inputs + 1, inputs + 2, output + 1) != (first == count))
        return 1;
    if (output[0] != guard || output[1] != (first == count ? guard : first * stride) ||
        output[2] != guard)
        return 2;
    if (inputs[0] != guard || inputs[1] != count || inputs[2] != stride || inputs[3] != guard)
        return 3;
    for (unsigned i = 0; i < words; ++i)
        if (expected[i] != actual[i])
            return 4;
    return 0;
}

int run(void)
{
    static const uint64_t strides[] = { 352, 2520 };
    static const uint32_t generations[] = { 0, 1, 255, 65535, 0x7fffffff, 0xffffffff };

    for (unsigned s = 0; s < 2; ++s)
        for (unsigned count = 0; count <= max_slots; ++count)
            for (unsigned mask = 0; mask < (1U << count); ++mask)
                for (unsigned g = 0; g < 6; ++g) {
                    int result = check(strides[s], count, mask, generations[g]);
                    if (result)
                        return result;
                }
    return 0;
}

int main(void) { return run(); }

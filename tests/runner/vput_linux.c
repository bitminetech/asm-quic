#include <stdint.h>

extern uint64_t quic_vput(const uint64_t *value, const uint64_t *available, void *out);

struct output {
    uint64_t before;
    uint64_t width;
    uint8_t bytes[8];
    uint64_t after;
};

static int check(uint64_t value, uint64_t capacity, uint64_t width, uint64_t encoded)
{
    const uint64_t canary = UINT64_C(0x1e25bd19cf43958e);
    struct output output = {canary, canary, {0xb0, 0xb1, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7}, canary};
    uint64_t stored_value = value;
    uint64_t stored_capacity = capacity;
    const int fits = capacity >= width;
    const uint64_t status = quic_vput(&stored_value, &stored_capacity, &output.width);

    if (status != (fits ? 0 : 1) || output.width != (fits ? width : canary))
        return 1;
    if (stored_value != value || stored_capacity != capacity || output.before != canary || output.after != canary)
        return 2;
    for (unsigned i = 0; i < 8; ++i) {
        const uint8_t expected = fits && i < width ? encoded >> (8 * (width - 1 - i)) : 0xb0 + i;
        if (output.bytes[i] != expected)
            return 3;
    }
    return 0;
}

int quic_vput_vectors(void)
{
    static const struct {
        uint64_t value;
        uint64_t width;
        uint64_t encoded;
    } vectors[] = {
        {0, 1, 0x00},
        {37, 1, 0x25},
        {63, 1, 0x3f},
        {64, 2, 0x4040},
        {15293, 2, 0x7bbd},
        {16383, 2, 0x7fff},
        {16384, 4, 0x80004000},
        {494878333, 4, 0x9d7f3e7d},
        {1073741823, 4, 0xbfffffff},
        {1073741824, 8, UINT64_C(0xc000000040000000)},
        {151288809941952652, 8, UINT64_C(0xc2197c5eff14e88c)},
        {UINT64_C(4611686018427387903), 8, UINT64_MAX},
    };
    for (unsigned i = 0; i < sizeof vectors / sizeof vectors[0]; ++i) {
        for (uint64_t capacity = 0; capacity <= 9; ++capacity) {
            const int failure = check(vectors[i].value, capacity, vectors[i].width, vectors[i].encoded);
            if (failure)
                return 1 + 10 * i + capacity;
        }
        if (check(vectors[i].value, UINT64_MAX, vectors[i].width, vectors[i].encoded))
            return 1;
    }
    return 0;
}

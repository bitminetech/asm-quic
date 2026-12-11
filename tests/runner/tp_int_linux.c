typedef unsigned long long u64;
typedef unsigned char u8;

struct Result {
    u64 length;
    u8 bytes[24];
};

static const struct {
    u64 id, value, length;
    u8 bytes[17];
} vectors[] = {
#include "tp_int_vectors.h"
};

extern u64 quic_tp_int(const u64 *id, const u64 *value, const u64 *available,
                       struct Result *out);

int run(void) {
    for (unsigned i = 0; i < sizeof(vectors) / sizeof(*vectors); ++i) {
        for (unsigned j = 0; j <= 19; ++j) {
            u64 capacity = j == 19 ? ~0ULL : j;
            u64 id = vectors[i].id;
            u64 value = vectors[i].value;
            struct {
                u64 before;
                struct Result result;
                u64 after;
            } block;
            u8 *raw = (u8 *)&block;
            const u8 poison = 0xa5 ^ (u8)i ^ (u8)j;
            for (unsigned k = 0; k < sizeof(block); ++k)
                raw[k] = poison;
            u64 status = quic_tp_int(&id, &value, &capacity, &block.result);
            if (id != vectors[i].id || value != vectors[i].value ||
                capacity != (j == 19 ? ~0ULL : j))
                return 1;
            if (capacity < vectors[i].length) {
                if (status != 1)
                    return 2;
                for (unsigned k = 0; k < sizeof(block); ++k)
                    if (raw[k] != poison)
                        return 3;
            } else {
                if (status != 0 || block.result.length != vectors[i].length)
                    return 4;
                for (unsigned k = 0; k < sizeof(block.result.bytes); ++k) {
                    u8 expected = k < vectors[i].length ? vectors[i].bytes[k] : poison;
                    if (block.result.bytes[k] != expected)
                        return 5;
                }
                for (unsigned k = 0; k < sizeof(u64); ++k)
                    if (raw[k] != poison || raw[sizeof(block) - 1 - k] != poison)
                        return 6;
            }
        }
    }
    return 0;
}

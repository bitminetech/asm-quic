#include <stdint.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif

typedef uint64_t CORE conversion(const uint64_t *, const uint64_t *, uint64_t *);
extern conversion quic_conn_at, quic_conn_index, quic_stream_at, quic_stream_index;

static int check(conversion *at, conversion *index, uint64_t base, uint64_t stride, uint64_t count)
{
    const uint64_t guard = UINT64_C(0xbaadaa5555aa9201);
    uint64_t table = base;
    for (uint64_t i = 0; i < count; ++i) {
        uint64_t input = i, expected = base + i * stride;
        uint64_t offset[] = {guard, ~expected, guard};
        uint64_t result[] = {guard, ~i, guard};
        if (at(&table, &input, offset + 1) || table != base || input != i ||
            offset[0] != guard || offset[1] != expected || offset[2] != guard)
            return 1;
        if (index(&table, offset + 1, result + 1) || table != base ||
            offset[0] != guard || offset[1] != expected || offset[2] != guard ||
            result[0] != guard || result[1] != i || result[2] != guard)
            return 2;
    }
    return 0;
}

int run(void)
{
    int result = check(quic_conn_at, quic_conn_index, 1480, 2520, 65535);
    if (result)
        return result;
    result = check(quic_stream_at, quic_stream_index, 4000, 352, 1048576);
    if (result)
        return 2 + result;
    result = check(quic_stream_at, quic_stream_index, 1480 + 65535 * 2520, 352, 1048576);
    return result ? 4 + result : 0;
}

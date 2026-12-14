typedef __UINT64_TYPE__ u64;
typedef __SIZE_TYPE__ size_t;

#if defined(__APPLE__)
#define LOCAL_ASM_NAME(name) __asm__(#name)
#else
#define LOCAL_ASM_NAME(name)
#endif

extern u64 quic_range_insert(void *space, const u64 *index, const u64 *pn)
    LOCAL_ASM_NAME(quic_range_insert);
extern u64 quic_recv_pn(void *space, const u64 *pn, u64 *seen) LOCAL_ASM_NAME(quic_recv_pn);

static int receive(void *space, u64 number, u64 expected_seen) {
    u64 pn = number, seen = ~(u64)0;
    return quic_recv_pn(space, &pn, &seen) == 0 && pn == number && seen == expected_seen;
}

enum { count_word = 9, ranges = 10, capacity = 12, words = 128 };

static int matches(const u64 *actual, const u64 *expected) {
    for (size_t i = 0; i < words; ++i)
        if (actual[i] != expected[i]) return 0;
    return 1;
}

static int leaf(u64 count, u64 index, u64 pn) {
    u64 space[words], expected[words];
    for (size_t i = 0; i < words; ++i)
        space[i] = 0x9dfe7de55bf86231ULL + i;
    space[count_word] = count;
    for (size_t i = 0; i < words; ++i) expected[i] = space[i];

    u64 status = 2;
    if (count <= capacity && index <= count) {
        status = 0;
        if (index < capacity) {
            u64 next = count < capacity ? count + 1 : capacity;
            expected[count_word] = next;
            expected[ranges + 2 * index] = pn;
            expected[ranges + 2 * index + 1] = pn;
            for (u64 i = index + 1; i < next; ++i) {
                expected[ranges + 2 * i] = space[ranges + 2 * (i - 1)];
                expected[ranges + 2 * i + 1] = space[ranges + 2 * (i - 1) + 1];
            }
        }
    }

    u64 index_word = index, packet_word = pn;
    return quic_range_insert(space, &index_word, &packet_word) == status &&
        index_word == index && packet_word == pn && matches(space, expected);
}

int run(void) {
    for (u64 count = 0; count <= capacity + 1; ++count)
        for (u64 index = 0; index <= capacity + 1; ++index)
            if (!leaf(count, index, 0) || !leaf(count, index, 0xc2a905ff56f2be11ULL)) return 1;
    if (!leaf(~(u64)0, 0, 1) || !leaf(0, ~(u64)0, 1)) return 2;

    u64 space[words], expected[words];
    for (size_t i = 0; i < words; ++i) space[i] = expected[i] = 0;
    space[count_word] = 1;
    space[ranges] = space[ranges + 1] = 10;
    expected[count_word] = 2;
    expected[ranges] = expected[ranges + 1] = 20;
    expected[ranges + 2] = expected[ranges + 3] = 10;
    if (!receive(space, 20, 0) || !matches(space, expected)) return 3;
    expected[count_word] = 3;
    expected[ranges + 4] = expected[ranges + 5] = 4;
    if (!receive(space, 4, 0) || !matches(space, expected)) return 4;

    space[count_word] = expected[count_word] = capacity;
    for (u64 i = 0; i < capacity; ++i) {
        u64 endpoint = 100 - 4 * i;
        space[ranges + 2 * i] = expected[ranges + 2 * i] = endpoint;
        space[ranges + 2 * i + 1] = expected[ranges + 2 * i + 1] = endpoint;
    }
    if (!receive(space, 40, 0) || !matches(space, expected)) return 5;
    return 0;
}

#if defined(__APPLE__)
int main(void) { return run(); }
#endif

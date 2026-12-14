typedef __UINT64_TYPE__ u64;
typedef __SIZE_TYPE__ size_t;

#if defined(__APPLE__)
#define LOCAL_ASM_NAME(name) __asm__(#name)
#else
#define LOCAL_ASM_NAME(name)
#endif

extern u64 quic_range_remove(void *space, const u64 *index) LOCAL_ASM_NAME(quic_range_remove);
extern u64 quic_recv_pn(void *space, const u64 *pn, u64 *seen) LOCAL_ASM_NAME(quic_recv_pn);

static int receive(void *space, u64 number, u64 expected_seen) {
    u64 pn = number, seen = ~(u64)0;
    return quic_recv_pn(space, &pn, &seen) == 0 && pn == number && seen == expected_seen;
}

enum { count_word = 9, first_word = 10, capacity = 12 };

static int check(u64 count, u64 index, int zero_trailer) {
    u64 space[128], expected[128];
    const u64 saved_index = index;
    for (size_t j = 0; j < 128; ++j) space[j] = 0xbf57af82e5622045ULL + j;
    for (size_t j = 0; j < capacity; ++j) {
        space[first_word + 2*j] = 1200 - 10*j;
        space[first_word + 2*j + 1] = 1202 - 10*j;
        if (zero_trailer && j >= count)
            space[first_word + 2*j] = space[first_word + 2*j + 1] = 0;
    }
    space[count_word] = count;
    for (size_t j = 0; j < 128; ++j) expected[j] = space[j];

    u64 status = 2;
    if (count <= capacity && index < count) {
        status = 0;
        expected[count_word] = count - 1;
        for (u64 j = index; j + 1 < count; ++j) {
            expected[first_word + 2*j] = space[first_word + 2*j + 2];
            expected[first_word + 2*j + 1] = space[first_word + 2*j + 3];
        }
    }
    if (quic_range_remove(space, &index) != status || index != saved_index) return 1;
    for (size_t j = 0; j < 128; ++j)
        if (space[j] != expected[j]) return 2;
    return 0;
}

int run(void) {
    for (u64 count = 0; count <= capacity; ++count)
        for (u64 index = 0; index <= capacity; ++index)
            for (int zero = 0; zero <= 1; ++zero) {
                int result = check(count, index, zero);
                if (result) return result;
            }
    if (check(13, 0, 0) || check(~(u64)0, 0, 0) || check(12, ~(u64)0, 0)) return 3;

    /* Receiving 9 joins [10,12] and [5,8] and shifts the third slot. */
    static u64 space[128];
    space[count_word] = 3;
    space[first_word] = 10;
    space[first_word + 1] = 12;
    space[first_word + 2] = 5;
    space[first_word + 3] = 8;
    space[first_word + 4] = 1;
    space[first_word + 5] = 2;
    if (!receive(space, 9, 0) || space[count_word] != 2 ||
        space[first_word] != 5 || space[first_word + 1] != 12 ||
        space[first_word + 2] != 1 || space[first_word + 3] != 2 ||
        space[first_word + 4] != 1 || space[first_word + 5] != 2 ||
        !receive(space, 9, 1)) return 4;
    return 0;
}

#if defined(__APPLE__)
int main(void) { return run(); }
#endif

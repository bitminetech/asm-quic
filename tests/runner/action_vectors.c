/* Freestanding Linux checks of the action queue, including canaries and rollback. */
typedef unsigned long long u64;
extern u64 quic_action(u64 *, const u64 *, u64 *);

int run(void) {
    u64 storage[96], request[2], result[3];
    for (u64 seed = 0; seed < 4; ++seed)
    for (u64 used = 0; used <= 12; used += 2)
    for (u64 words = 2; words <= 65; ++words)
    for (u64 tail = 0; tail < 10; ++tail) {
        u64 count = used * 8, offset = 24 + count;
        u64 size = 8 * words;
        u64 room = tail == 0 ? 0 : size + tail - 2;
        u64 kind = 0xfedcba9876543210ULL * seed;
        u64 poison = 0x385fba8cd00dad00ULL ^ kind;
        for (u64 i = 0; i < 96; ++i) storage[i] = poison + i;
        u64 *list = storage + 1;
        list[0] = offset + room;
        list[1] = 24;
        list[2] = count;
        request[0] = kind;
        request[1] = size;
        result[0] = result[1] = result[2] = poison;
        u64 ok = room >= size;
        if (quic_action(list, request, result + 1) != !ok) return 1;
        if (request[0] != kind || request[1] != size) return 2;
        if (result[0] != poison || result[2] != poison ||
            result[1] != (ok ? offset : poison)) return 3;
        for (u64 i = 0; i < 96; ++i) {
            u64 expected = poison + i;
            if (i == 1) expected = offset + room;
            if (i == 2) expected = 24;
            if (i == 3) expected = count + (ok ? size : 0);
            if (ok && i >= 4 + used && i < 4 + used + words)
                expected = i == 4 + used ? size : i == 5 + used ? kind : 0;
            if (storage[i] != expected) return 4;
        }
    }
    return 0;
}

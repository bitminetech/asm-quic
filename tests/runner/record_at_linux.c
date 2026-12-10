typedef unsigned long long u64;

extern u64 quic_record_at(const void *, const u64 *, u64 *);

enum { sent = 0x890 / 8, capacity = 0x898 / 8, head = 0x8a0 / 8 };
static u64 connection[head + 1];

int run(void) {
    static const struct { u64 cap, head, index, slot; } vectors[] = {
        {1, 0, 0, 0},
        {31, 29, 0, 29},
        {31, 29, 1, 30},
        {31, 29, 2, 0},
        {31, 29, 30, 28},
        {65535, 65534, 65534, 65533},
        {131071, 131070, 131070, 131069},
    };
    for (unsigned i = 0; i < sizeof vectors / sizeof vectors[0]; ++i) {
        const u64 base = 0x8000002000000000ULL;
        struct { u64 before, value, after; } out = {17, ~0ULL, 29};
        u64 index = vectors[i].index;
        connection[sent] = base;
        connection[capacity] = vectors[i].cap;
        connection[head] = vectors[i].head;
        if (quic_record_at(connection, &index, &out.value) != 0 ||
            out.value != base + 128 * vectors[i].slot ||
            out.before != 17 || out.after != 29 ||
            index != vectors[i].index || connection[sent] != base ||
            connection[capacity] != vectors[i].cap || connection[head] != vectors[i].head)
            return i + 1;
    }
    return 0;
}

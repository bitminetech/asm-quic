/* Freestanding vectors for the actual helper. Expected results follow the
 * repository's unsigned count < capacity requirement independently. */
typedef unsigned long long u64;
extern u64 quic_ring_free(const void *, u64 *);

void *memset(void *dst, int value, unsigned long size) {
    unsigned char *p = dst;
    while (size--) *p++ = (unsigned char)value;
    return dst;
}

struct vector { u64 count, capacity, expected; };
static const struct vector vectors[] = {
    {0, 0, 0}, {0, 1, 1}, {1, 1, 0}, {2, 1, 0},
    {0x7fffffffffffffffULL, 0x8000000000000000ULL, 1},
    {0xffffffffffffffffULL, 0xffffffffffffffffULL, 0},
    {0xfffffffffffffffeULL, 0xffffffffffffffffULL, 1}
};

int run(void) {
    u64 connection[278] = {0};
    for (unsigned i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        u64 out = 0xdeadbeefdeadbeefULL;
        connection[0x898 / 8] = vectors[i].capacity;
        connection[0x8a8 / 8] = vectors[i].count;
        if (quic_ring_free(connection, &out) != 0 || out != vectors[i].expected)
            return 1;
        for (unsigned j = 0; j < 278; ++j) {
            u64 expected = j == 0x898 / 8 ? vectors[i].capacity :
                j == 0x8a8 / 8 ? vectors[i].count : 0;
            if (connection[j] != expected) return 2;
        }
    }
    return 0;
}

/* Freestanding boundary vectors for the linked admission gate. */
typedef unsigned long long u64;
extern u64 quic_may_elicit(const void *, const u64 *, const u64 *, const u64 *, u64 *);

void *memset(void *dst, int value, unsigned long size) {
    unsigned char *p = dst;
    while (size--) *p++ = (unsigned char)value;
    return dst;
}

#define MAX_WORD (~0ULL)
struct vector {
    u64 count, capacity, flight, window, packet, refs, space, needs_ref, expected;
};

static const struct vector vectors[] = {
    {0, 0, 0, 1200, 2, 0, 8, 0, 0},           /* ring full despite both bypasses */
    {1, 1, 0, 1200, 0, 0, 0, 0, 0},           /* ring full without a probe */
    {2, 1, 0, 1200, 0, 0, 8, 0, 0},           /* count above capacity */
    {0, 1, 0, 1200, 0, 5, 0, 1, 1},           /* exact window room, last free ref */
    {0, 1, 0, 1199, 0, 5, 0, 1, 0},           /* one byte short */
    {0, 1, 0, 1200, 2, 6, 8, 1, 0},           /* refs full despite both bypasses */
    {0, 1, 0, 1200, 0, MAX_WORD, 0, MAX_WORD, 0}, /* nonzero needs_ref */
    {0, 1, 0, 1200, 0, MAX_WORD, 0, 0, 1},    /* no reference required */
    {0, 1, 100, 0, 2, 0, 0, 0, 1},           /* no second window reservation */
    {0, 1, 100, 0, 0, 0, 8, 0, 1},           /* probe may exceed the window */
    {0, 1, 100, 0, 4, 0, 4, 0, 0},           /* adjacent flags are ignored */
    {0, 1, MAX_WORD - 1200, MAX_WORD, 0, 0, 0, 0, 1},
    {0, 1, MAX_WORD - 1199, MAX_WORD, 0, 0, 0, 0, 0},
    {0, 1, MAX_WORD, 0, 0, 0, 8, 0, 1},      /* overflow with probe bypass */
    {0x7fffffffffffffffULL, 0x8000000000000000ULL, 1, 1201, 0, 0, 0, 0, 1},
    {0x8000000000000000ULL, 0x7fffffffffffffffULL, 1, 1201, 0, 0, 0, 0, 0},
};

int run(void) {
    for (unsigned i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        const struct vector *v = &vectors[i];
        u64 connection[280] = {0};
        u64 packet_fields[2] = {v->packet, v->refs};
        u64 space = v->space;
        u64 needs_ref = v->needs_ref;
        u64 output[3] = {MAX_WORD, MAX_WORD, MAX_WORD};
        connection[0x898 / 8] = v->capacity;
        connection[0x8a8 / 8] = v->count;
        connection[0x8b0 / 8] = v->flight;
        connection[0x8b8 / 8] = v->window;
        if (quic_may_elicit(connection, packet_fields, &space, &needs_ref, &output[1]) != 0 ||
            output[1] != v->expected || output[0] != MAX_WORD || output[2] != MAX_WORD)
            return (int)i + 1;
        if (packet_fields[0] != v->packet || packet_fields[1] != v->refs ||
            space != v->space || needs_ref != v->needs_ref)
            return (int)i + 1;
        for (unsigned j = 0; j < 280; ++j) {
            u64 expected = j == 0x898 / 8 ? v->capacity :
                j == 0x8a8 / 8 ? v->count :
                j == 0x8b0 / 8 ? v->flight :
                j == 0x8b8 / 8 ? v->window : 0;
            if (connection[j] != expected) return (int)i + 1;
        }
    }
    return 0;
}

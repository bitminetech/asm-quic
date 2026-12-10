/* Expected values follow RFC 9002 section 7.3.2 and Appendix B.6. */
typedef unsigned long long u64;
extern u64 quic_cc_lost(void *, const u64 *, const u64 *);

enum { CWND = 0x8b8 / 8, THRESHOLD, RECOVERY, CONNECTION_WORDS = 0x9d8 / 8 };
struct vector { u64 recovery, sent, window, threshold, new_recovery, new_window, new_threshold; };
static const struct vector vectors[] = {
    {10, 9, 12000, 7000, 10, 12000, 7000},
    {10, 10, 12000, 7000, 10, 12000, 7000},
    {10, 11, 2400, 2400, 12, 2400, 1200},
    {10, 11, 4799, 7000, 12, 2400, 2399},
    {10, 11, 4800, 7000, 12, 2400, 2400},
    {10, 11, 4803, 7000, 12, 2401, 2401},
    {0x7fffffffffffffffULL, 0x8000000000000000ULL, ~0ULL, 2400,
     0x8000000000000001ULL, 0x7fffffffffffffffULL, 0x7fffffffffffffffULL},
    {0x8000000000000000ULL, 0x7fffffffffffffffULL, 10000, 8000,
     0x8000000000000000ULL, 10000, 8000},
};

int run(void) {
    const u64 guard = 0xafafafafafafafafULL;
    u64 guarded[CONNECTION_WORDS + 2];
    u64 *connection = guarded + 1;
    for (unsigned i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        const struct vector *v = &vectors[i];
        u64 sent = v->sent;
        u64 now = sent + 1;
        for (unsigned j = 0; j < CONNECTION_WORDS + 2; ++j)
            guarded[j] = guard;
        connection[CWND] = v->window;
        connection[THRESHOLD] = v->threshold;
        connection[RECOVERY] = v->recovery;
        if (quic_cc_lost(connection, &sent, &now) != 0) return 1;
        if (sent != v->sent || now != v->sent + 1) return 2;
        for (unsigned j = 0; j < CONNECTION_WORDS; ++j) {
            u64 expected = j == CWND ? v->new_window :
                j == THRESHOLD ? v->new_threshold :
                j == RECOVERY ? v->new_recovery : guard;
            if (connection[j] != expected) return 3;
        }
        if (guarded[0] != guard || guarded[CONNECTION_WORDS + 1] != guard) return 4;
    }
    return 0;
}

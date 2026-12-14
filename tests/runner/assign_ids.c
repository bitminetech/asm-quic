/* Compare the entire state with an oldest-first walk of the pending streams. */
typedef unsigned long long word;
extern word quic_assign_ids(word *, const word *);

enum { conn = 1480, table = conn + 2520, stride = 352, slots = 5,
       heap = table + slots * stride, words = heap / 8 + 32 };
static word state[words], expected[words];
static const unsigned order[slots] = {3, 1, 4, 0, 2}; /* oldest first */

static int check(word server, unsigned n, unsigned pending, word initial, word credit)
{
    const word none = ~0ULL;
    word offset = conn;
    for (unsigned i = 0; i < words; ++i) state[i] = 0;
    state[0] = sizeof state;
    state[1] = 1;
    state[912/8] = conn;
    state[920/8] = 1;
    state[928/8] = table;
    state[936/8] = slots;
    state[944/8] = heap;
    state[952/8] = sizeof state - heap;
    word *c = state + conn/8;
    c[0] = (1ULL << 32) | 7;
    c[16/8] = server;
    c[2080/8] = initial + credit;
    c[2152/8] = initial;
    c[2184/8] = n ? order[n-1] : none;
    for (unsigned i = 0; i < n; ++i) {
        word *s = state + (table + order[i] * stride)/8;
        s[0] = (1ULL << 32) | (1 + i);
        s[2] = 7;
        s[3] = i ? order[i-1] : none;
        s[4] = (pending >> i) & 1 ? none : i * 4 + (1 - server);
    }
    for (unsigned i = 0; i < words; ++i) expected[i] = state[i];
    word opened = initial;
    for (unsigned i = 0; i < n && opened < initial + credit; ++i) {
        if ((pending >> i) & 1) {
            expected[(table + order[i] * stride + 32)/8] = 4 * opened + server;
            ++opened;
        }
    }
    expected[(conn + 2152)/8] = opened;
    for (unsigned repeat = 0; repeat < 2; ++repeat) {
        if (quic_assign_ids(state, &offset) || offset != conn) return 1;
        for (unsigned i = 0; i < words; ++i)
            if (state[i] != expected[i]) return 2;
    }
    return 0;
}

int run(void)
{
    for (unsigned role = 0; role < 2; ++role)
        for (unsigned n = 0; n <= slots; ++n)
            for (unsigned mask = 0; mask < (1U << n); ++mask)
                for (unsigned credit = 0; credit <= slots + 1; ++credit) {
                    if (check(role, n, mask, 0, credit)) return 1;
                    if (check(role, n, mask, (1ULL << 60) - credit, credit)) return 2;
                }
    return 0;
}

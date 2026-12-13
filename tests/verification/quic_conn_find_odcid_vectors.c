typedef unsigned long long word;
typedef unsigned char byte;

extern word quic_conn_find_odcid(const word *, const word *, const word *,
                                const word *, const word *, word *);

enum { BASE = 1480, STRIDE = 2520, SLOTS = 12, ODCID = 232 };
static word node[(BASE + STRIDE * SLOTS) / 8];
static const word socket_id = 19;
static const word address[4] = {6, 443, 0x9a0088c0f6002001ULL, 0x15070000ULL};
static const word id[4] = {20, 0x0807060504030201ULL, 0x100f0e0d0c0b0a09ULL, 0x14131211};

static word *slot(unsigned index) {
    return node + (BASE + STRIDE * index) / 8;
}

static void set_slot(unsigned index, const word *cid) {
    word *s = slot(index);
    s[0] = 1ULL << 32;
    s[1] = 1;
    s[2] = 1;
    s[4] = socket_id;
    for (unsigned i = 0; i < 4; ++i) {
        s[5 + i] = address[i];
        s[ODCID / 8 + i] = cid[i];
    }
}

static word hash_node(void) {
    word result = 0;
    for (unsigned i = 0; i < sizeof node / sizeof(word); ++i)
        result = (result << 1 | result >> 63) ^ node[i];
    return result;
}

static int check(const word *cid, word capacity, word status, word offset) {
    word out[3] = {0x3377, ~0ULL, 0x1290};
    word before = hash_node();
    word got = quic_conn_find_odcid(cid, &socket_id, address, node, &capacity, out + 1);
    return got != status || out[1] != offset || out[0] != 0x3377 ||
        out[2] != 0x1290 || before != hash_node();
}

int run(void) {
    node[0] = sizeof node;
    node[912 / 8] = BASE;
    if (check(id, 32, 0, 0)) return 1;
    node[920 / 8] = SLOTS;

    for (unsigned i = 0; i < SLOTS; ++i) set_slot(i, id);
    slot(0)[0] = 7;
    slot(1)[2] = 0;
    slot(2)[1] = 5;
    slot(3)[4] ^= 1;
    slot(4)[ODCID / 8] = 19;
    slot(5)[ODCID / 8 + 1] ^= 1;
    slot(6)[ODCID / 8 + 2] ^= 1;
    slot(7)[ODCID / 8 + 3] ^= 1;
    slot(8)[5] ^= 1;
    slot(9)[8] ^= 1;
    if (check(id, 32, 0, BASE + 10 * STRIDE)) return 2;
    slot(10)[0] = 0;
    if (check(id, 32, 0, BASE + 11 * STRIDE)) return 3;
    slot(11)[0] = 0;
    if (check(id, 32, 0, 0)) return 4;

    for (unsigned i = 0; i < 32; ++i)
        if (check((const word *)0, i, 1, ~0ULL)) return 5;
    const word bad_length[4] = {~0ULL, 0, 0, 0};
    if (check(bad_length, 32, 0, 0)) return 6;
    for (unsigned len = 0; len <= 20; ++len) {
        word variable[4] = {len, 0, 0, 0};
        for (unsigned i = 0; i < len; ++i)
            ((byte *)(variable + 1))[i] = (byte)(0x7a + i);
        set_slot(0, variable);
        if (check(variable, 32, 0, BASE)) return 7;
        ((byte *)(variable + 1))[len] = 1;
        if (check(variable, 32, 0, 0)) return 8;
    }
    return 0;
}
int main(void) { return run(); }

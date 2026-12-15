typedef unsigned long long word;
extern word quic_stream_lost(word *, const word *);

enum {
    size = 352/8, flags = 48/8, prefix = 112/8, count = 128/8, ranges = 136/8,
    ack = 200/8, fin_lost = 128, reset = 2048
};

static int check(word origin, unsigned bits, unsigned position) {
    word s[size], expected[size];
    for (unsigned i = 0; i < size; ++i)
        s[i] = 0x2734123481119000ULL + i;
    s[flags] = 0x4000000000000002ULL | ((bits & 1) ? reset : 0) |
               ((bits & 8) ? fin_lost : 0);
    s[ack] = ((bits & 2) ? 1ULL << 63 : 0) | 5;
    s[prefix] = origin + 4;
    s[count] = 0x554433221100ff00ULL;
    if (position >= 4) {
        s[count] += 4;
        for (unsigned i = 0; i < 4; ++i) {
            s[ranges + 2*i] = origin + 10 + 10*i;
            s[ranges + 2*i+1] = origin + 15 + 10*i;
        }
    }
    const word start[] = {0, 2, 0, 5, 50, 12, 26, 15};
    const word end[] = {4, 6, 0, 8, 55, 13, 28, 20};
    word request[] = {origin+start[position], origin+end[position], (bits >> 2) & 1};
    for (unsigned i = 0; i < size; ++i) expected[i] = s[i];
    if (!(bits & 1)) {
        if ((bits & 6) == 4) expected[flags] |= fin_lost;
        if (position == 1 || position == 3) {
            expected[count]++;
            expected[ranges] = origin + (position == 1 ? 4 : 5);
            expected[ranges+1] = request[1];
        } else if (position == 4) {
            expected[ranges+7] = origin + 55;
        } else if (position == 6) {
            expected[count]--;
            expected[ranges+4] = origin + 26;
            expected[ranges+5] = origin + 45;
        } else if (position == 7) {
            expected[count]--;
            expected[ranges+1] = origin + 25;
            for (unsigned i = 2; i < 6; ++i) expected[ranges+i] = s[ranges+i+2];
        }
    }
    if (quic_stream_lost(s,request)) return 1;
    if (request[0] != origin+start[position] || request[1] != origin+end[position] ||
        request[2] != ((bits >> 2) & 1)) return 2;
    for (unsigned i = 0; i < size; ++i)
        if (s[i] != expected[i]) return 3 + position*24 + (i < ranges ? 0 : i-ranges+1);
    return 0;
}

int run(void) {
    const word origins[] = {0, (1ULL<<63)-16, (1ULL<<63), ~0ULL-55};
    for (unsigned i = 0; i < 4; ++i)
        for (unsigned b = 0; b < 16; ++b)
            for (unsigned p = 0; p < 8; ++p) {
                int code = check(origins[i],b,p);
                if (code) return code;
            }
    return 0;
}

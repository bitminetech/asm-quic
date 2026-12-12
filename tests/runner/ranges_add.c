typedef unsigned long long word;
extern word quic_ranges_add(word *, const word *);

static word smaller(word first, word second) {
    return first < second ? first : second;
}

static word larger(word first, word second) {
    return first > second ? first : second;
}

static void erase(word *list, unsigned count, unsigned index) {
    for (unsigned slot = index; slot + 1 < count; ++slot) {
        list[1 + 2 * slot] = list[3 + 2 * slot];
        list[2 + 2 * slot] = list[4 + 2 * slot];
    }
}

static word expected(word *list, const word *request) {
    word start = request[0], end = request[1], cap = request[2];
    unsigned count = list[0] & 255;
    if ((cap != 4 && cap != 6) || count > cap || start > end)
        return 2;

    unsigned first = 0;
    while (first < count && list[2 + 2 * first] < start)
        ++first;

    if (first < count && list[1 + 2 * first] <= end) {
        start = smaller(start, list[1 + 2 * first]);
        end = larger(end, list[2 + 2 * first]);
        while (first + 1 < count && list[3 + 2 * first] <= end) {
            end = larger(end, list[4 + 2 * first]);
            erase(list, count, first + 1);
            --count;
        }
    } else if (count < cap) {
        for (unsigned slot = count; slot > first; --slot) {
            list[1 + 2 * slot] = list[2 * slot - 1];
            list[2 + 2 * slot] = list[2 * slot];
        }
        ++count;
    } else {
        if (cap == 6)
            return 1;
        if (first == count)
            --first;
        start = smaller(start, list[2 * count - 1]);
        end = larger(end, list[2 * count]);
        while (first + 1 < count) {
            erase(list, count, first + 1);
            --count;
        }
    }
    list[1 + 2 * first] = start;
    list[2 + 2 * first] = end;
    list[0] = (list[0] & ~255ULL) | count;
    return 0;
}

static unsigned check(word cap, unsigned count, word origin, word start, word end) {
    word list[15], oracle[15];
    word request[5] = {0xd311, start, end, cap, 0xf476};
    for (unsigned wordIndex = 0; wordIndex < 15; ++wordIndex)
        list[wordIndex] = 0x11ee223355779900ULL + 0x030d057e9bc111d1ULL * wordIndex;
    list[1] = (origin ^ 0xaabbccddeeff1100ULL) & ~255ULL;
    list[1] |= count;
    for (unsigned n = 0; n < count && n < 6; ++n) {
        list[2 + 2 * n] = origin + 4 + 8 * n;
        list[3 + 2 * n] = origin + 6 + 8 * n;
    }
    for (unsigned wordIndex = 0; wordIndex < 15; ++wordIndex)
        oracle[wordIndex] = list[wordIndex];

    word status = expected(oracle + 1, request + 1);
    if (quic_ranges_add(list + 1, request + 1) != status)
        return 1;
    if (request[0] != 0xd311 || request[1] != start || request[2] != end ||
        request[3] != cap || request[4] != 0xf476)
        return 2;
    for (unsigned wordIndex = 0; wordIndex < 15; ++wordIndex)
        if (list[wordIndex] != oracle[wordIndex])
            return 3;
    return 0;
}

int run(void) {
    const word origins[] = {0, (1ULL << 63) - 24, (1ULL << 63), ~0ULL - 64};
    for (word cap = 4; cap <= 6; cap += 2) {
        for (unsigned n = 0; n <= cap; ++n)
            for (unsigned k = 0; k < sizeof(origins) / sizeof(*origins); ++k)
                for (unsigned first = 0; first <= 52; ++first)
                    for (unsigned last = 0; last <= 52; ++last) {
                        unsigned rc = check(cap, n, origins[k], origins[k] + first, origins[k] + last);
                        if (rc)
                            return rc;
                    }
        for (unsigned n = cap + 1; n < 256; ++n) {
            unsigned rc = check(cap, n, 0, 4, 7);
            if (rc)
                return rc;
        }
    }
    const word invalid[] = {0, 1, 3, 5, 7, 1ULL << 63, ~0ULL};
    for (unsigned k = 0; k < sizeof(invalid) / sizeof(*invalid); ++k) {
        unsigned rc = check(invalid[k], 0, 0, 4, 7);
        if (rc)
            return rc;
    }
    return 0;
}

int main(void) {
    return run();
}

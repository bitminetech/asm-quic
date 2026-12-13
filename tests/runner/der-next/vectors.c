typedef unsigned long long word;
typedef unsigned char byte;

extern word quic_der_next(const byte *, const word *, word *);

_Alignas(8) static byte buffer[65568];

static int check(const byte *base, word offset, word n, word status, word start, word stop)
{
    word extent[4] = {9, n, offset, 11};
    const byte *input = base + offset;
    word output[5] = {0x5a, ~0ULL, ~0ULL, ~0ULL, 0xa5};
    if (quic_der_next(base, extent + 1, output + 1) != status)
        return 1;
    if (output[0] != 0x5a || output[4] != 0xa5)
        return 2;
    if (status == 0) {
        if (output[1] != input[0] || output[2] != start || output[3] != stop)
            return 3;
    } else if (output[1] != ~0ULL || output[2] != ~0ULL || output[3] != ~0ULL) {
        return 4;
    }
    if (extent[0] != 9 || extent[1] != n || extent[2] != offset || extent[3] != 11)
        return 5;
    return 0;
}

int run(void)
{
    static const struct {
        byte prefix[5];
        unsigned extent, status, start, stop;
    } cases[] = {
        {{4, 0}, 0, 2, 0, 0},
        {{4, 0}, 1, 2, 0, 0},
        {{4, 0}, 8, 0, 2, 2},
        {{0x20, 1}, 3, 0, 2, 3},
        {{4, 0x7f}, 128, 2, 0, 0},
        {{4, 0x7f}, 129, 0, 2, 129},
        {{4, 0x80}, 10, 2, 0, 0},
        {{4, 0x81, 0x7f}, 131, 2, 0, 0},
        {{4, 0x81, 0x80}, 2, 2, 0, 0},
        {{4, 0x81, 0x80}, 130, 2, 0, 0},
        {{4, 0x81, 0x80}, 131, 0, 3, 131},
        {{4, 0x81, 0xff}, 258, 0, 3, 258},
        {{4, 0x82, 0, 0xff}, 260, 2, 0, 0},
        {{4, 0x82, 1, 0}, 3, 2, 0, 0},
        {{4, 0x82, 1, 0}, 259, 2, 0, 0},
        {{4, 0x82, 1, 0}, 260, 0, 4, 260},
        {{4, 0x82, 0xff, 0xff}, 65538, 2, 0, 0},
        {{4, 0x82, 0xff, 0xff}, 65539, 0, 4, 65539},
        {{4, 0x83, 1, 0, 0}, 65541, 2, 0, 0},
        {{4, 0xff, 1, 1, 1}, 65000, 2, 0, 0},
    };
    for (unsigned pair = 0; pair < 65536; ++pair) {
        byte *p = buffer + (pair % 8);
        p[0] = (byte)(pair >> 8);
        p[1] = (byte)pair;
        word status = p[0] != 0 && (p[0] & 31) != 31 && p[1] == 0 ? 0 : 2;
        int failure = check(buffer, pair % 8, 2, status, 2, 2);
        if (failure)
            return failure;
    }
    for (unsigned i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
        for (unsigned offset = 0; offset < 24; ++offset) {
            byte *p = buffer + offset;
            for (unsigned j = 0; j < 5; ++j)
                p[j] = cases[i].prefix[j];
            int failure = check(buffer, offset, cases[i].extent, cases[i].status,
                cases[i].start, cases[i].stop);
            if (failure)
                return 10 + failure;
        }
    }
    return 0;
}

/* 65,536 initial byte pairs and 480 boundary cases. */
#ifdef __APPLE__
int main(void) {
    return run();
}
#endif

/* Both outer SEQUENCE headers have already been consumed. */
typedef unsigned char Byte;
typedef unsigned long long Word;
extern Word quic_cert_spki(const Byte *, const Word *, Word *);

static const Byte p256[] = {
    0x30, 19, 6, 7, 0x2a, 0x86, 0x48, 0xce, 0x3d, 2, 1,
    6, 8, 0x2a, 0x86, 0x48, 0xce, 0x3d, 3, 1, 7, 3, 66, 0, 4
};
static const Byte ed[] = {0x30, 5, 6, 3, 0x2b, 0x65, 0x70, 3, 33, 0};

static int check(const Byte *prefix, Word size, Word count, Word pos, Word mask, Word expected) {
    _Alignas(8) Byte data[104], before[104];
    Word length[3] = {43, count, 71};
    Word out[3] = {3, 0xdeadbeef, 7};
    for (Word i = 0; i < sizeof(data); ++i) {
        Byte value = i < size ? prefix[i] : (Byte)(i * 19 + 3);
        before[i] = data[i] = value ^ (i == pos ? mask : 0);
    }
    if (quic_cert_spki(data, length + 1, out + 1) ||
        length[0] != 43 || length[1] != count || length[2] != 71 ||
        out[0] != 3 || out[1] != expected || out[2] != 7)
        return 1;
    for (Word i = 0; i < sizeof(data); ++i)
        if (data[i] != before[i])
            return 1;
    return 0;
}

static int exercise(const Byte *prefix, Word size, Word n, Word kind) {
    for (Word len = 0; len <= 104; ++len)
        if (check(prefix, size, len, 0, 0, len == n ? kind : 0))
            return 1;
    for (Word pos = 0; pos < n; ++pos)
        for (Word mask = 1; mask < 256; ++mask)
            if (check(prefix, size, n, pos, mask, pos < size ? 0 : kind))
                return 1;
    return 0;
}

int run(void) {
    return exercise(p256, sizeof(p256), 89, 1) || exercise(ed, sizeof(ed), 42, 2);
}

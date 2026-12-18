/* Exercise the two certificate time encodings through the core ABI. */
typedef unsigned char Byte;
typedef unsigned long long Word;
extern Word quic_der_time(const Byte *, const Word *, Word *);

static int check(const char *text, Word n, Word tag, Word start, Word valid, Word seconds) {
    _Alignas(8) Byte data[40];
    Word tlv[3] = {tag, start, start + n};
    Word out[4] = {17, 3, 4, 19};
    for (Word i = 0; i < sizeof(data); i++)
        data[i] = i >= start && i - start < n ? (Byte)text[i - start] : 0xa5;
    if (quic_der_time(data, tlv, out + 1) || out[0] != 17 || out[3] != 19 ||
        out[1] != valid || out[2] != seconds ||
        tlv[0] != tag || tlv[1] != start || tlv[2] != start + n)
        return 1;
    for (Word i = 0; i < sizeof(data); i++)
        if (data[i] != (i >= start && i - start < n ? (Byte)text[i - start] : 0xa5))
            return 1;
    return 0;
}

static void pair(char *p, Word n) {
    p[0] = '0' + n / 10;
    p[1] = '0' + n % 10;
}

int run(void) {
    static const Byte lengths[12] = {31,28,31,30,31,30,31,31,30,31,30,31};
    Word days = 0;
    char time[16] = "00000101235959Z";
    for (Word y = 1; y <= 9999; y++) {
        pair(time, y / 100);
        pair(time + 2, y % 100);
        for (Word m = 1; m <= 12; m++) {
            Word count = lengths[m - 1] + (m == 2 && !(y % 4) && (y % 100 || !(y % 400)));
            days += count;
            pair(time + 4, m);
            pair(time + 6, count);
            Word stamp = (days - 719162) * 86400 - 1;
            Word cursor = (m + y) % 8;
            if (check(time, 15, 24, cursor, 1, stamp)) return 1;
            if (1950 <= y && y <= 2049 && check(time + 2, 13, 23, cursor, 1, stamp)) return 2;
            pair(time + 6, count + 1);
            if (check(time, 15, 24, cursor, 0, 0)) return 3;
        }
    }
    for (Word cursor = 0; cursor < 8; cursor++) {
        if (check("691231235959Z", 13, 23, cursor, 1, ~0ULL) ||
            check("700101000000Z", 13, 23, cursor, 1, 0)) return 4;
        const char *bad[] = {"00000101000000Z", "19700001000000Z", "20001301000000Z",
            "20250100000000Z", "20250101240000Z", "20250101006000Z", "20250101000060Z",
            "19700101000000z", "19700101000000+", "20250101000000Z0"};
        for (Word i = 0; i < sizeof(bad) / sizeof(bad[0]); i++)
            if (check(bad[i], i == 9 ? 16 : 15, 24, cursor, 0, 0)) return 5;
        char digits[16] = "20240229000000Z";
        for (Word i = 0; i < 14; i++) {
            char saved = digits[i];
            digits[i] = (char)0xff;
            if (check(digits, 15, 24, cursor, 0, 0)) return 6;
            digits[i] = saved;
        }
        for (Word n = 0; n < 15; n++)
            if (check(digits, n, 24, cursor, 0, 0)) return 7;
        if (check(digits, 15, 23, cursor, 0, 0) || check(digits, 15, 22, cursor, 0, 0))
            return 8;
    }
    return 0;
}

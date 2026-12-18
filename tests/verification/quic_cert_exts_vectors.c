/* Compare the linked scanner to ETHLIB at every cursor alignment. */
typedef unsigned char Byte;
typedef unsigned long long Word;
extern Word quic_cert_exts(const Byte *, const Word *, Word *);

static const unsigned short rows[] = {
#include "extensions.h"
};

int run(void) {
    _Alignas(8) Byte input[2064];
    for (Word i = 0; i < sizeof(rows) / sizeof(rows[0]);) {
        Word n = rows[i++], found = rows[i++], start = rows[i++], stop = rows[i++];
        if (n > 2048 || i + n > sizeof(rows) / sizeof(rows[0]))
            return 1;
        for (Word skip = 0; skip < 8; skip++) {
            Word bounds[] = {n, skip};
            Word answer[] = {1, 3, 5, 7, 9};
            for (Word j = 0; j < sizeof(input); j++)
                input[j] = j >= skip && j < skip + n ? rows[i + j - skip] : 0xa5;
            if (quic_cert_exts(input, bounds, answer + 1) ||
                bounds[0] != n || bounds[1] != skip || answer[0] != 1 || answer[4] != 9 ||
                answer[1] != found || answer[2] != start || answer[3] != stop)
                return 2;
            for (Word j = 0; j < sizeof(input); j++)
                if (input[j] != (j >= skip && j < skip + n ? rows[i + j - skip] : 0xa5))
                    return 3;
        }
        i += n;
    }
    return 0;
}

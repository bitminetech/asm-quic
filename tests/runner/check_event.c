/* Malformed and truncated portable event records. Vary the outputs
 * independently of the public control fields. */
#include <stdint.h>
typedef uint64_t word;

extern word quic_check_event(const word *, const word *, word *);

static int address(const word *p)
{
    return (p[0] == 4 || p[0] == 6) && p[1] < 65536;
}

static word reference(const word *p, word room)
{
    if (room < 16 || p[0] > room || p[0] < 16 || (p[0] & 7)) return 0;
    switch (p[1]) {
    case 1: return p[0] >= 64 && p[7] <= 65535 && p[7] <= p[0]-64 && address(p+3);
    case 2: return p[0] == 120 && p[8] <= 48 && address(p+4);
    case 3: return p[0] == 32;
    case 4: return p[0] >= 32 && p[3] <= p[0]-32;
    case 5: return p[0] == 24;
    case 6:
    case 7: return p[0] == 32 && p[3] < (1ULL << 62);
    default: return 0;
    }
}

static word event[8200];

int run(void)
{
    static const word sizes[] = {0,8,15,16,23,24,31,32,33,40,56,64,72,112,120,128,65592,65600,~7ULL,~0ULL};
    static const word values[] = {0,1,4,6,8,9,48,49,65535,65536,(1ULL<<62)-1,1ULL<<62,~0ULL};
    for (word k = 0; k <= 9; ++k)
    for (unsigned s = 0; s < sizeof sizes/sizeof *sizes; ++s)
    for (unsigned t = 0; t < sizeof sizes/sizeof *sizes - 2; ++t)
    for (unsigned i = 0; i < sizeof values/sizeof *values; ++i)
    for (unsigned j = 0; j < 4; ++j) {
        word in = sizes[t];
        word out[] = {77,~values[i],33};
        event[0] = sizes[s];
        event[1] = k == 9 ? ~0ULL : k;
        event[3] = event[7] = event[8] = values[i];
        if (k == 1 || k == 2) {
            event[k+2] = j == 0 ? 4 : j == 1 ? 6 : j == 2 ? 5 : ~0ULL;
            event[k+3] = j == 1 ? values[i] : 65535;
        }
        word want = reference(event,in);
        if (quic_check_event(event, &in, out+1)) return 1;
        if (out[1] != want) return 2;
        if (in != sizes[t] || out[0] != 77 || out[2] != 33) return 3;
    }
    return 0;
}

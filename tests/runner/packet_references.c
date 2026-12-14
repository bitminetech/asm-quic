#include <stdint.h>

typedef uint64_t word;
extern word quic_add_ref(word *, const word *);
extern word quic_crx_touches(const word *, const word *, word *);
extern word quic_ref_stream(const word *, const word *, word *);

static int append(void)
{
    const word guard = UINT64_C(0x777788889999aaaa);
    for (word n = 0; n < 6; ++n) {
        word packet[22], ref[] = {guard, ~n, guard ^ n, guard};
        for (unsigned i = 0; i < 22; ++i)
            packet[i] = guard + i;
        packet[7] = n;
        if (quic_add_ref(packet + 1, ref + 1)) return 1;
        for (unsigned i = 0; i < 22; ++i) {
            unsigned pos = 9 + 2 * n;
            word expected = i == 7 ? n + 1 : i == pos ? ~n : i == pos + 1 ? guard ^ n : guard + i;
            if (packet[i] != expected) return 2;
        }
        if (ref[0] != guard || ref[1] != ~n || ref[2] != (guard ^ n) || ref[3] != guard) return 3;
    }
    return 0;
}

static int touches(void)
{
    static word received[] = {0, 1, 2, 5, 8, 12, 15, UINT64_MAX - 2, UINT64_MAX};
    for (word n = 0; n <= 4; ++n) {
        received[0] = n;
        for (word i = 0; i <= 19; ++i) for (word j = 0; j <= 19; ++j) {
            word query[] = {i < 17 ? i : UINT64_MAX - (19 - i), j < 17 ? j : UINT64_MAX - (19 - j)};
            word out[] = {17, 3, 29}, want = 0;
            for (unsigned k = 0; k < n; ++k)
                want |= received[2*k+1] <= query[1] && query[0] <= received[2*k+2];
            if (quic_crx_touches(received, query, out + 1)) return 4;
            if (out[0] != 17 || out[1] != want || out[2] != 29) return 5;
        }
    }
    return 0;
}

static int lookup(void)
{
    static word state[1024];
    const word base = 4000, offset = 6144;
    state[0] = sizeof state;
    state[912/8] = 1480;
    state[920/8] = 1;
    state[928/8] = base;
    state[936/8] = 3;
    state[944/8] = base + 3 * 352;
    state[952/8] = sizeof state - state[944/8];
    for (word i = 0; i < 6; ++i) for (word used = 0; used <= 1; ++used) {
        word index = i == 5 ? UINT32_MAX : i;
        for (word generation = 0xffff; generation <= 0x10001; ++generation) {
            for (unsigned k = 0; k < 3; ++k)
                state[(base + 352*k)/8] = (used << 32) | generation;
            for (word bad = 0; bad < 2; ++bad) {
                word ref = index << 32 | (((generation + bad) & 65535) << 16) | 7;
                state[offset/8] = ref;
                word out[] = {31, ~0ULL, 37};
                word want = index < 3 && used && !bad ? base + 352*index : 0;
                if (quic_ref_stream(state, &offset, out + 1)) return 6;
                if (out[0] != 31 || out[1] != want || out[2] != 37 || state[offset/8] != ref) return 7;
            }
        }
    }
    return 0;
}

int run(void)
{
    int result = append();
    if (!result) result = touches();
    if (!result) result = lookup();
    return result;
}

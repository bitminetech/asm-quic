typedef unsigned char byte;
typedef unsigned long long word;
struct sample {
    word state, flags, previous_until, configured, sent, largest, first;
    word next_pn, now, smooth, variance, max_delay, count;
    word role, phase, due, toggled, phase_first, deadline, remaining, phase_pn;
    byte client[32], server[32], rx[48], next[48], hp[16];
    byte updated_client[32], updated_server[32], previous[48], current[48], tx[48], future[48];
};
#include "maybe_key_update.h"

extern void invoke_maybe_key_update(byte *, byte *);
static byte arena[3072] __attribute__((aligned(16)));
static byte expected[sizeof arena];

static void put(byte *p, word n) {
    for (unsigned i = 0; i < 8; ++i) p[i] = (byte)(n >> (8 * i));
}

int run(void) {
    for (unsigned k = 0; k < sizeof vectors / sizeof vectors[0]; ++k) {
        const struct sample *v = &vectors[k];
        for (unsigned pass = 0; pass < 16; ++pass) {
            unsigned conn = 320 + 8 * pass;
            for (unsigned i = 0; i < sizeof arena; ++i)
                arena[i] = (byte)(13 * i + k + 119 * pass);
            put(arena + 200, v->configured);
            put(arena + 208, v->now);
            put(arena + conn + 8, v->state);
            put(arena + conn + 72, v->flags);
            put(arena + conn + 2008, v->previous_until);
            put(arena + conn + 2016, v->sent);
            put(arena + conn + 1352, v->largest);
            put(arena + conn + 2024, v->first);
            put(arena + conn + 1344, v->next_pn);
            put(arena + conn + 0x830, v->max_delay);
            put(arena + conn + 0x8e0, v->smooth);
            put(arena + conn + 0x8e8, v->variance);
            put(arena + conn + 0x8f8, v->count);
            put(arena + conn + 16, v->role);
            for (unsigned i = 0; i < 32; ++i) {
                arena[conn + 1832 + i] = v->client[i];
                arena[conn + 1864 + i] = v->server[i];
            }
            put(arena + conn + 1992, v->phase);
            for (unsigned i = 0; i < 48; ++i) {
                arena[conn + 1608 + i] = v->rx[i];
                arena[conn + 1896 + i] = v->next[i];
            }
            for (unsigned i = 0; i < 16; ++i) arena[conn + 1688 + i] = v->hp[i];
            for (unsigned i = 0; i < sizeof arena; ++i) expected[i] = arena[i];
            for (unsigned i = 0; i < 32; ++i) {
                expected[conn + 1832 + i] = v->updated_client[i];
                expected[conn + 1864 + i] = v->updated_server[i];
            }
            for (unsigned i = 0; i < 48; ++i) {
                if (v->due) expected[conn + 1944 + i] = v->previous[i];
                expected[conn + 1608 + i] = v->current[i];
                if (v->due) expected[conn + 1656 + i] = v->tx[i];
                expected[conn + 1896 + i] = v->future[i];
            }
            put(expected + conn + 1992, v->toggled);
            put(expected + conn + 2024, v->phase_first);
            if (v->due) put(expected + conn + 2000, v->phase_pn);
            put(expected + conn + 2008, v->deadline);
            put(expected + conn + 2016, v->remaining);
            invoke_maybe_key_update(arena + conn, arena);
            for (unsigned i = 0; i < sizeof arena; ++i)
                if (arena[i] != expected[i]) return 2;
        }
    }
    return 0;
}

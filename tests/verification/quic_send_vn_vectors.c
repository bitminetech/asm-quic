typedef unsigned char byte;
typedef unsigned long long word;
struct sample {
    unsigned d, s, extent, count, next;
    byte dcid[20], scid[20], route[40], key[32], counter[8], after[8], action[120];
};
#include "send_vn.h"

extern void invoke_send_vn(void *, void *, void *, void *);
static byte area[1024] __attribute__((aligned(16)));
static byte expected[sizeof area];

static void store(byte *p, word x) {
    for (unsigned i = 0; i < 8; ++i) p[i] = (byte)(x >> (8*i));
}

static void put(byte *p, const byte *q, unsigned n) {
    for (unsigned i = 0; i < n; ++i) p[i] = q[i];
}

int run(void) {
    for (unsigned i = 0; i < sizeof vectors / sizeof vectors[0]; ++i) {
        const struct sample *v = &vectors[i];
        for (unsigned k = 0; k < 8; ++k) {
            unsigned b = 16 + (k % 2) * 8;
            byte *node = area + b, *scratch = area + b + 288;
            byte *header = area + b + 320, *event = area + b + 384;
            byte *dcid = area + 512 + k, *scid = area + 552 + (7-k);
            byte *list = area + b + 608;
            for (unsigned j = 0; j < sizeof area; ++j) area[j] = (byte)(17*j + k + 31*i);
            put(node + 224, v->key, 32);
            put(node + 256, v->counter, 8);
            store(scratch + 8, (word)list);
            store(header, (word)dcid);
            store(header + 8, v->d);
            store(header + 16, (word)scid);
            store(header + 24, v->s);
            put(dcid, v->dcid, v->d);
            put(scid, v->scid, v->s);
            put(event + 16, v->route, 40);
            store(list, v->extent);
            store(list + 8, 24);
            store(list + 16, v->count);
            put(expected, area, sizeof area);
            put(expected + b + 256, v->after, 8);
            store(expected + b + 608 + 16, v->next);
            put(expected + b + 608 + 24 + v->count, v->action, v->next - v->count);
            invoke_send_vn(node, scratch, header, event);
            for (unsigned j = 0; j < sizeof area; ++j)
                if (area[j] != expected[j]) return j < b+608 ? 2 : 3;
        }
    }
    return 0;
}

/* Vectors generated from RFC 9002 by tests/generator/detect_loss.py. */
typedef unsigned long long u64;
extern u64 quic_detect_loss(void *, const u64 *);
#include "detect_loss_layout.h"

enum { MAX_PACKETS = 8, MAX_ACKS = 4, STATE_WORDS = 1024 };
enum { CONN = 0x600, RING = 0x1800, HISTORY = 0x1d00 };
enum { PACKET_SIZE = 100, LIVE = 1ULL << 24, ELICIT = 2, FLIGHT = 4 };
struct packet { u64 pn, sent, space, flags; };
struct vector {
    u64 now, largest, latest, smooth, space, first, packet_count, ack_count;
    u64 lost, timer, event, span;
    struct packet packets[MAX_PACKETS], acks[MAX_ACKS];
};
#include "detect_loss_vectors.h"

static u64 state[STATE_WORDS], want[STATE_WORDS];
#define WORD(array, byte_offset) ((array)[(byte_offset) / sizeof(u64)])

static u64 packet_off(unsigned i) {
    return RING + ((i + MAX_PACKETS - 2) % MAX_PACKETS) * SR_SIZE;
}

static u64 space_off(u64 index) {
    return CONN + C_SPACES + index * SP_SIZE;
}

static int check(const struct vector *v) {
    for (unsigned i = 0; i < STATE_WORDS; ++i) state[i] = 0;
    WORD(state, ST_SIZE) = sizeof(state);
    WORD(state, ST_NOW) = v->now;
    WORD(state, CONN + C_SENT) = RING;
    WORD(state, CONN + C_SENT_CAP) = MAX_PACKETS;
    WORD(state, CONN + C_SENT_HEAD) = MAX_PACKETS - 2;
    WORD(state, CONN + C_SENT_COUNT) = v->packet_count;
    WORD(state, CONN + C_RTT_FIRST) = v->first;
    WORD(state, CONN + C_RTT_LATEST) = v->latest;
    WORD(state, CONN + C_RTT_SMOOTH) = v->smooth;
    WORD(state, CONN + C_RTT_MIN) = 123;
    WORD(state, CONN + C_CWND) = 12000;
    WORD(state, CONN + C_SSTHRESH) = 7000;
    for (unsigned i = 0; i < 3; ++i) {
        WORD(state, space_off(i) + SP_LOSS_TIME) = 7777777 + i;
        WORD(state, space_off(i) + SP_LARGEST_ACKED) = i == v->space ? v->largest : ~0ULL;
    }
    for (unsigned i = 0; i < v->packet_count; ++i) {
        const struct packet *p = &v->packets[i];
        u64 slot = packet_off(i);
        WORD(state, slot + SR_PN) = p->pn;
        WORD(state, slot + SR_TIME) = p->sent;
        WORD(state, slot + SR_INFO) = PACKET_SIZE | p->space << 16 | p->flags << 24 | LIVE;
        if (p->flags & ELICIT) WORD(state, space_off(p->space) + SP_ELICIT)++;
        if (p->flags & FLIGHT) WORD(state, CONN + C_IN_FLIGHT) += PACKET_SIZE;
    }
    u64 trailer = RING + MAX_PACKETS * SR_SIZE;
    WORD(state, trailer + QPH_OFFSET) = HISTORY;
    WORD(state, trailer + QPH_CAP) = MAX_ACKS;
    WORD(state, trailer + QPH_COUNT) = v->ack_count;
    for (unsigned i = 0; i < v->ack_count; ++i) {
        u64 off = HISTORY + i * QPH_ENTRY_SIZE;
        WORD(state, off + QPH_PN) = v->acks[i].pn;
        WORD(state, off + QPH_TIME) = v->acks[i].sent;
        WORD(state, off + QPH_INFO) = v->acks[i].space | QPH_ACKED;
    }
    for (unsigned i = 0; i < STATE_WORDS; ++i) want[i] = state[i];

    if (v->space < 3) WORD(want, space_off(v->space) + SP_LOSS_TIME) = v->timer;
    for (unsigned i = 0; i < v->packet_count; ++i) {
        if (!(v->lost & (1ULL << i))) continue;
        const struct packet *p = &v->packets[i];
        WORD(want, packet_off(i) + SR_INFO) &= ~LIVE;
        if (p->flags & ELICIT) WORD(want, space_off(p->space) + SP_ELICIT)--;
        if (p->flags & FLIGHT) WORD(want, CONN + C_IN_FLIGHT) -= PACKET_SIZE;
    }
    if (v->event) {
        WORD(want, CONN + C_CWND) = 6000;
        WORD(want, CONN + C_SSTHRESH) = 6000;
        WORD(want, CONN + C_RECOVERY) = v->now;
    }
    if (v->span > 3000 && v->smooth == 0) {
        WORD(want, CONN + C_CWND) = 2400;
        WORD(want, CONN + C_RECOVERY) = 0;
        WORD(want, CONN + C_RTT_MIN) = v->latest;
    }

    u64 request[2] = {CONN, v->space};
    if (quic_detect_loss(state, request) != (v->space < 3 ? 0 : 2)) return 1;
    if (request[0] != CONN || request[1] != v->space) return 2;
    for (unsigned i = 0; i < STATE_WORDS; ++i) if (want[i] != state[i]) return 3;
    return 0;
}

int run(void) {
    for (unsigned i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        int failed = check(&vectors[i]);
        if (failed) return 4 * (i + 1) + failed;
    }
    return 0;
}

/* Direct object tests for the internal key-discard and handshake request ABIs.
 * The simulated heap has two CRYPTO buddies, a TLS block and a sent ring.
 * Compare the complete node, including untouched payload and allocator metadata. */
#include "discard_layout.h"
typedef unsigned long long u64;
extern u64 quic_discard_space(void *, const u64 *);
extern u64 quic_confirm(void *, const u64 *);
extern u64 quic_handshake_complete(void *, const u64 *);

enum { CONN = ST_FIXED, HEAP = 16384, TLS = HEAP + 8192 + HB_HEADER,
       RING = HEAP + 16384 + HB_HEADER, WORDS = (HEAP + 32768) / 8 };
enum mode { DISCARD, CONFIRM, NO_TLS, CLIENT, SERVER };
static u64 state[WORDS], want[WORDS];
#define AT(buf, off) ((buf)[(off) / 8])
#define S(off) AT(state, off)
#define W(off) AT(want, off)
#define NONE (~0ULL)
#define FREE_BIT (1ULL << 32)
#define LIVE ((u64)SRF_LIVE << 24)

static void push(unsigned off, unsigned order) {
    W(HEAP + off) = FREE_BIT | order;
    W(HEAP + off + HB_NEXT) = NONE;
    W(HEAP + off + HB_PREV) = NONE;
    W(ST_HEAP_FREE + 8 * order) = off;
}

static int check(enum mode action, unsigned space, unsigned buffers, unsigned wrapped) {
    const int confirming = action == CONFIRM || action == NO_TLS;
    u64 req[] = {CONN, space};
    const unsigned sp = CONN + C_SPACES + space * SP_SIZE;
    unsigned other = (space + 1) % 3;
    for (unsigned i = 0; i < WORDS; ++i) state[i] = 0;
    S(ST_SIZE) = sizeof(state);
    S(ST_CONN_OFF) = CONN;
    S(ST_CONN_COUNT) = 1;
    S(ST_NOW) = 1234;
    S(ST_HEAP_OFF) = HEAP;
    S(ST_HEAP_SIZE) = S(ST_HEAP_USED) = 32768;
    for (unsigned i = 0; i < 64; ++i) S(ST_HEAP_FREE + 8 * i) = NONE;
    S(HEAP) = S(HEAP + 4096) = 12;
    S(TLS - HB_HEADER) = 13;
    S(RING - HB_HEADER) = 14;
    S(CONN + C_GEN) = (1ULL << 32) | 1; /* C_USED and nonzero generation */
    S(CONN + C_STATE) = confirming ? CS_ACTIVE : CS_HANDSHAKE;
    S(CONN + C_FLAGS) = CF_VALIDATED | (confirming ? CF_COMPLETE : 0);
    S(CONN + C_ROLE) = action == SERVER;
    S(CONN + C_TLS) = action == NO_TLS ? 0 : TLS;
    S(CONN + C_PTO_COUNT) = 4;
    S(CONN + C_LOSS_AT) = 1400;
    S(CONN + C_SENT) = RING;
    S(CONN + C_SENT_CAP) = 4;
    for (unsigned i = 0; i < 3; ++i)
        S(CONN + C_SPACES + i * SP_SIZE + SP_LOSS_TIME) = 1500;
    S(sp + SP_FLAGS) = SPF_RX | SPF_TX | SPF_ACK_NOW;
    S(sp + SP_ACK_COUNT) = 3;
    S(sp + SP_NRANGES) = 1;
    S(sp + SP_LOSS_TIME) = 1400;
    S(sp + SP_ACK_AT) = 1360;
    S(sp + SP_LAST_ELICIT) = 1200;
    if (buffers & 1) {
        S(sp + SP_CTX) = HEAP + HB_HEADER;
        S(sp + SP_CTX_LEN) = 89;
        S(sp + SP_CTX_SENT) = 51;
    }
    if (buffers & 2) S(sp + SP_CRX) = HEAP + 4096 + HB_HEADER;
    if (wrapped) {
        S(CONN + C_SENT_HEAD) = 3;
        S(CONN + C_SENT_COUNT) = 2;
        S(CONN + C_IN_FLIGHT) = 125;
        S(sp + SP_ELICIT) = 1;
        S(RING + 3 * SR_SIZE + SR_INFO) = LIVE | ((SRF_FLIGHT | SRF_ELICIT) << 24)
                                        | (space << 16) | 125;
        S(RING + SR_INFO) = LIVE | (other << 16) | 48;
    }
    for (unsigned i = 0; i < WORDS; ++i) want[i] = state[i];
    if (action == CLIENT || action == SERVER) {
        W(TLS + T_STAGE) = TS_DONE;
        W(CONN + C_STATE) = CS_ACTIVE;
        W(CONN + C_FLAGS) |= CF_COMPLETE | CF_TELL;
        if (action == SERVER) W(CONN + C_FLAGS) |= CF_DONE_FRAME | CF_CONFIRMED;
    }
    if (action != CLIENT) {
        W(sp + SP_FLAGS) = SPF_DISCARDED;
        W(sp + SP_CTX) = W(sp + SP_CRX) = 0;
        W(sp + SP_CTX_LEN) = W(sp + SP_CTX_SENT) = 0;
        W(sp + SP_ACK_COUNT) = W(sp + SP_ELICIT) = 0;
        W(sp + SP_ACK_AT) = W(sp + SP_LOSS_TIME) = W(sp + SP_LAST_ELICIT) = NONE;
        W(CONN + C_PTO_COUNT) = 0;
        W(CONN + C_LOSS_AT) = 1500;
        if (wrapped) {
            W(CONN + C_SENT_HEAD) = W(CONN + C_IN_FLIGHT) = 0;
            W(CONN + C_SENT_COUNT) = 1;
            W(RING + 3 * SR_SIZE + SR_INFO) &= ~LIVE;
        }
        if (buffers == 3) {
            W(ST_HEAP_USED) -= 8192;
            push(0, 13);
        } else if (buffers) {
            W(ST_HEAP_USED) -= 4096;
            push(buffers == 1 ? 0 : 4096, 12);
        }
        if (confirming) W(CONN + C_FLAGS) |= CF_CONFIRMED;
        if (action == CONFIRM) {
            W(CONN + C_TLS) = 0;
            W(ST_HEAP_USED) -= 8192;
            if (buffers == 3) {
                W(ST_HEAP_FREE + 8 * 13) = NONE;
                push(0, 14);
            } else push(8192, 13);
        }
    }
    u64 status = action == DISCARD ? quic_discard_space(state, req) :
                 confirming ? quic_confirm(state, req) : quic_handshake_complete(state, req);
    if (status || req[0] != CONN || req[1] != space) return 1;
    for (unsigned i = 0; i < WORDS; ++i) if (state[i] != want[i]) return 1;
    if (action != CLIENT) {
        if (quic_discard_space(state, req) || req[0] != CONN || req[1] != space) return 1;
        for (unsigned i = 0; i < WORDS; ++i) if (state[i] != want[i]) return 1;
    }
    return 0;
}

int run(void) {
    unsigned id = 0;
    for (unsigned mode = DISCARD; mode <= SERVER; ++mode)
        for (unsigned space = 0; space < 3; ++space) {
            if (mode != DISCARD && space != SPACE_HANDSHAKE) continue;
            for (unsigned mask = 0; mask < 4; ++mask)
                for (unsigned ring = 0; ring < 2; ++ring) {
                    ++id;
                    if (check(mode, space, mask, ring)) return id;
                }
        }
    return 0;
}

#include "quic_conn_output_layout.h"

typedef unsigned long long Word;
typedef unsigned char Byte;

enum { CONNECTION = 4096, STREAM = 12288, HEAP = 16384, NOW = 500 };
enum { RING = HEAP + HB_HEADER, RING_CAP = 7, DESC = RING + RING_CAP * SR_SIZE };
enum { HISTORY_BLOCK = HEAP + 1024, INITIAL = 0, HANDSHAKE = 1, APP = 2 };
static const Word none = ~0ULL;
static const Word connection_offset = CONNECTION;
static _Alignas(16) Byte state[HEAP + 2048];
static _Alignas(16) Byte scratch[QUIC_SCRATCH_SIZE];
static _Alignas(16) Byte actions[QUIC_BL_FIXED + 2 * (MAX_DATAGRAM + 72)];

extern Word quic_conn_output(Byte *, const Word *, Byte *);

static void write_word(Byte *buffer, Word offset, Word value)
{
    for (unsigned i = 0; i < 8; ++i)
        buffer[offset + i] = (Byte)(value >> (8 * i));
}

static Word read_word(const Byte *buffer, Word offset)
{
    Word value = 0;
    for (unsigned i = 0; i < 8; ++i)
        value |= (Word)buffer[offset + i] << (8 * i);
    return value;
}

static void put(Word offset, Word value) { write_word(state, offset, value); }
static void conn(Word offset, Word value) { put(CONNECTION + offset, value); }
static Word get(Word offset) { return read_word(state, CONNECTION + offset); }
static Word space(unsigned id) { return CONNECTION + C_SPACES + id * SP_SIZE; }

static void setup(void)
{
    for (Word i = 0; i < sizeof state; ++i)
        state[i] = 0;
    write_word(scratch, 0, sizeof scratch);
    write_word(scratch, SC_ACTIONS, (Word)actions);
    write_word(actions, QUIC_BL_SIZE, QUIC_BL_FIXED + MAX_DATAGRAM + 72);
    write_word(actions, QUIC_BL_OFFSET, QUIC_BL_FIXED);
    write_word(actions, QUIC_BL_COUNT, 0);
    put(ST_SIZE, sizeof state);
    put(ST_NOW, NOW);
    put(ST_STREAM_OFF, STREAM);
    put(ST_HEAP_OFF, HEAP);
    put(ST_HEAP_SIZE, 2048);
    put(ST_HEAP_USED, 2048);
    for (unsigned order = 0; order < 64; ++order)
        put(ST_HEAP_FREE + order * 8, none);
    put(HEAP + HB_ORDER, 10);
    put(HISTORY_BLOCK + HB_ORDER, 7);
    put(DESC + QPH_OFFSET, HISTORY_BLOCK + HB_HEADER);
    put(DESC + QPH_CAP, (128 - HB_HEADER) / QPH_ENTRY_SIZE);
    conn(C_STATE, CS_ACTIVE);
    conn(C_ROLE, 1);
    conn(C_SENT, RING);
    conn(C_SENT_CAP, RING_CAP);
    conn(C_RTT_FIRST, none);
    conn(C_STREAM_HEAD, none);
    conn(C_RETIRE_SEQ, none);
    conn(C_FLAGS, CF_VALIDATED);
    conn(C_CWND, 12000);
    for (unsigned id = INITIAL; id <= APP; ++id) {
        put(space(id) + SP_LOSS_TIME, none);
        put(space(id) + SP_ACK_AT, none);
    }
}

static Word send(void) { return quic_conn_output(state, &connection_offset, scratch); }
static Word action_size(void) { return read_word(actions, QUIC_BL_COUNT); }
static int underused(void) { return (get(C_FLAGS) & CF_CWND_UNDERUSED) != 0; }

static void initial_probe(void)
{
    conn(C_STATE, CS_HANDSHAKE);
    put(space(INITIAL) + SP_FLAGS, SPF_TX | SPF_PROBE);
}

static int sent_full_datagram(void)
{
    return action_size() &&
           read_word(actions, QUIC_BL_FIXED + QUIC_ACT_KIND) == QUIC_ACTION_SEND &&
           read_word(actions, QUIC_BL_FIXED + QUIC_ACT_COUNT) == MAX_DATAGRAM &&
           get(C_TX_BYTES) == MAX_DATAGRAM;
}

int run(void)
{
    /* The final full-credit Initial SEND spends its allowance and cancels PTO,
       even though the action buffer cannot accommodate a second datagram. */
    setup();
    initial_probe();
    conn(C_FLAGS, 0);
    conn(C_RX_BYTES, MAX_DATAGRAM / 3);
    if (send() || !sent_full_datagram() || get(C_LOSS_AT) != none)
        return 1;

    setup();
    initial_probe();
    conn(C_FLAGS, 0);
    conn(C_RX_BYTES, MAX_DATAGRAM / 3);
    put(space(HANDSHAKE) + SP_LOSS_TIME, NOW + 9);
    if (send() || !sent_full_datagram() || get(C_LOSS_AT) != NOW + 9)
        return 2;

    /* At entry the server has fewer bytes than the sender's datagram size.
       Retiming still runs, even with zero output room. */
    setup();
    initial_probe();
    conn(C_FLAGS, CF_CWND_UNDERUSED);
    conn(C_RX_BYTES, MAX_DATAGRAM / 3);
    conn(C_TX_BYTES, 1);
    conn(C_LOSS_AT, NOW + 99);
    write_word(actions, QUIC_BL_SIZE, QUIC_BL_FIXED);
    if (send() || action_size() || get(C_TX_BYTES) != 1 ||
        get(C_LOSS_AT) != none || !underused())
        return 3;

    /* Both sides exceed 64 bits, but the low word decides in each direction. */
    setup();
    initial_probe();
    conn(C_FLAGS, 0);
    conn(C_RX_BYTES, none / 3 + 1);
    conn(C_TX_BYTES, none - 5);
    if (send() || action_size() || get(C_LOSS_AT) != none)
        return 4;

    setup();
    initial_probe();
    conn(C_FLAGS, 0);
    conn(C_RX_BYTES, none / 3 + 1);
    if (send() || !sent_full_datagram() || get(C_LOSS_AT) == none)
        return 5;

    /* Empty, stream-limited, and connection-limited senders can leave
       either a positive residual below one datagram or a full datagram. */
    const Word residuals[] = {1, MAX_DATAGRAM - 1, MAX_DATAGRAM};
    for (unsigned i = 0; i < sizeof residuals / sizeof residuals[0]; ++i) {
        for (unsigned blocked = 0; blocked <= 2; ++blocked) {
            setup();
            put(space(APP) + SP_FLAGS, SPF_TX);
            conn(C_IN_FLIGHT, 12000 - residuals[i]);
            if (blocked) {
                conn(C_STREAM_HEAD, 0);
                conn(C_TX_MAX, blocked == 1 ? 8 : 0);
                put(STREAM + S_NEXT, none);
                put(STREAM + S_ID, 0);
                put(STREAM + S_TX_MAX, blocked == 1 ? 0 : 8);
                put(STREAM + S_WRITTEN, 8);
            }
            if (send() || action_size() || !underused())
                return 6 + blocked;
        }
    }

    /* External send limits preserve either preceding observation. */
    for (unsigned stop = 0; stop < 6; ++stop) {
        for (unsigned observed = 0; observed < 2; ++observed) {
            setup();
            conn(C_FLAGS, CF_VALIDATED | (observed ? CF_CWND_UNDERUSED : 0));
            conn(C_IN_FLIGHT, 12000 - MAX_DATAGRAM + 1);
            put(space(APP) + SP_FLAGS, SPF_TX);
            switch (stop) {
            case 0: write_word(actions, QUIC_BL_SIZE, QUIC_BL_FIXED); break;
            case 1: put(DESC + QPH_OFFSET, 0); put(DESC + QPH_CAP, 0); break;
            case 2: conn(C_SENT_COUNT, RING_CAP); break;
            case 3: put(space(APP) + SP_FLAGS, SPF_TX | SPF_DISCARDED); break;
            case 4: conn(C_STATE, CS_HANDSHAKE); break;
            case 5: conn(C_FLAGS, observed ? CF_CWND_UNDERUSED : 0); break;
            }
            if (send() || action_size() || underused() != (int)observed)
                return 9 + stop;
        }
    }

    /* An ordinarily admitted, committed datagram fills the window and
       replaces the previous application's underuse observation. */
    setup();
    initial_probe();
    conn(C_FLAGS, CF_VALIDATED | CF_CWND_UNDERUSED);
    conn(C_CWND, MAX_DATAGRAM);
    if (send() || !sent_full_datagram() || get(C_IN_FLIGHT) != MAX_DATAGRAM ||
        underused())
        return 15;

    /* Flow control opens, but one byte of residual window cannot admit
       the now-sendable stream bytes. Clear the previous observation. */
    setup();
    conn(C_FLAGS, CF_VALIDATED | CF_CWND_UNDERUSED);
    conn(C_IN_FLIGHT, 11999);
    conn(C_STREAM_HEAD, 0);
    conn(C_TX_MAX, 8);
    put(space(APP) + SP_FLAGS, SPF_TX);
    put(STREAM + S_NEXT, none);
    put(STREAM + S_ID, 0);
    put(STREAM + S_TX_MAX, 8);
    put(STREAM + S_WRITTEN, 8);
    if (send() || action_size() || underused())
        return 16;

    /* CRYPTO in each usable space is held by ordinary admission.
       Unusable spaces may still contain CRYPTO or a stale probe. */
    for (unsigned id = INITIAL; id <= APP; ++id) {
        setup();
        conn(C_FLAGS, CF_VALIDATED | CF_CWND_UNDERUSED);
        conn(C_IN_FLIGHT, 12000 - MAX_DATAGRAM + 1);
        put(space(APP) + SP_FLAGS, SPF_TX);
        put(space(id) + SP_FLAGS, SPF_TX);
        put(space(id) + SP_CTX_LEN, 9);
        put(space(id) + SP_CTX_SENT, 8);
        if (send() || action_size() || underused())
            return 17 + id;
    }

    setup();
    conn(C_IN_FLIGHT, 11999);
    put(space(APP) + SP_FLAGS, SPF_TX);
    put(space(INITIAL) + SP_FLAGS, SPF_TX | SPF_DISCARDED | SPF_PROBE);
    put(space(INITIAL) + SP_CTX_LEN, 9);
    put(space(HANDSHAKE) + SP_FLAGS, SPF_PROBE);
    if (send() || action_size() || !underused())
        return 20;

    /* A usable PTO probe can send through the congestion gate. Its
       committed packet consumes the residual window before the empty build. */
    setup();
    conn(C_FLAGS, CF_VALIDATED | CF_CWND_UNDERUSED);
    conn(C_IN_FLIGHT, 11999);
    put(space(APP) + SP_FLAGS, SPF_TX | SPF_PROBE);
    write_word(actions, QUIC_BL_SIZE, sizeof actions);
    if (send() || !action_size() || underused() || get(C_IN_FLIGHT) < 12000)
        return 21;

    setup();
    conn(C_FLAGS, CF_VALIDATED | CF_CWND_UNDERUSED);
    conn(C_IN_FLIGHT, 12000);
    put(space(APP) + SP_FLAGS, SPF_TX);
    if (send() || action_size() || underused())
        return 22;

    return 0;
}

#include "quic_datagram_layout.h"

typedef unsigned long long Word;
typedef unsigned char Byte;

enum { CONN = 4096, HEAP = 16384, RING = HEAP + HB_HEADER, RING_CAP = 7 };
enum { DESC = RING + RING_CAP * SR_SIZE, HISTORY_BLOCK = HEAP + 1024 };
enum { HISTORY = HISTORY_BLOCK + HB_HEADER, DATAGRAM = 1200, NOW = 500 };
enum { INITIAL = 0, HANDSHAKE = 1, APP = 2 };
static _Alignas(16) Byte state[HEAP + 2048];
static _Alignas(16) Byte scratch[QUIC_SCRATCH_SIZE];
static _Alignas(16) Byte outcome[QDG_DATA + DATAGRAM];
static Byte saved[sizeof state];

extern Word quic_datagram(Byte *, const Word *, Byte *, Byte *);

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
static Word get(Word offset) { return read_word(state, offset); }

static Word space(unsigned id) { return CONN + C_SPACES + id * SP_SIZE; }
static Word entry(unsigned index) { return HISTORY + index * QPH_ENTRY_SIZE; }

static void setup(unsigned history_order)
{
    for (Word i = 0; i < sizeof state; ++i)
        state[i] = 0;
    write_word(scratch, 0, sizeof scratch);
    put(ST_SIZE, sizeof state);
    put(ST_NOW, NOW);
    put(ST_HEAP_OFF, HEAP);
    put(ST_HEAP_SIZE, 2048);
    put(ST_HEAP_USED, 2048);
    for (unsigned order = 0; order < 64; ++order)
        put(ST_HEAP_FREE + order * 8, ~0ULL);
    put(HEAP + HB_ORDER, 10);
    put(CONN + C_STATE, CS_ACTIVE);
    put(CONN + C_ROLE, 1);
    put(CONN + C_SENT, RING);
    put(CONN + C_SENT_CAP, RING_CAP);
    put(CONN + C_RTT_FIRST, ~0ULL);
    put(CONN + C_STREAM_HEAD, ~0ULL);
    for (unsigned id = INITIAL; id <= APP; ++id) {
        put(space(id) + SP_NEXT_PN, 7 + id);
        put(space(id) + SP_ACK_AT, ~0ULL);
    }
    if (history_order != 0) {
        put(HISTORY_BLOCK + HB_ORDER, history_order);
        put(DESC + QPH_OFFSET, HISTORY);
        put(DESC + QPH_CAP, ((1ULL << history_order) - HB_HEADER) / QPH_ENTRY_SIZE);
    }
}

static void due_ack(unsigned id)
{
    const Word sp = space(id);
    put(sp + SP_FLAGS, SPF_TX | SPF_ACK_NOW);
    put(sp + SP_ACK_COUNT, 1);
    put(sp + SP_NRANGES, 1);
    put(sp + SP_RANGES, 3);
    put(sp + SP_RANGES + 8, 3);
}

static int recorded(unsigned index, unsigned id, Word provenance)
{
    const Word off = entry(index);
    return get(off + QPH_PN) == 7 + id &&
           get(off + QPH_TIME) == NOW &&
           get(off + QPH_INFO) == (id | provenance);
}

static Word build(Word room)
{
    const Word request[QDG_REQUEST_SIZE / 8] = {
        [QDG_CONN / 8] = CONN,
        [QDG_MAX / 8] = room,
    };
    return quic_datagram(state, request, scratch, outcome);
}

static void snapshot(void)
{
    for (Word i = 0; i < sizeof state; ++i)
        saved[i] = state[i];
}

static int unchanged(void)
{
    for (Word i = 0; i < sizeof state; ++i)
        if (state[i] != saved[i])
            return 0;
    return 1;
}

int run(void)
{
    /* Padding moves to the last coalesced packet. All three packets
       appear in history while none consumes a flight record. */
    setup(7);
    put(CONN + C_ROLE, 0);
    for (unsigned id = INITIAL; id <= APP; ++id)
        due_ack(id);
    if (build(DATAGRAM) || read_word(outcome, QDG_LEN) != DATAGRAM ||
        get(DESC + QPH_COUNT) != 3 || get(CONN + C_SENT_COUNT) != 0)
        return 1;
    for (unsigned id = INITIAL; id <= APP; ++id)
        if (!recorded(id, id, QPH_NONELICITING) || get(space(id) + SP_NEXT_PN) != 8 + id)
            return 2;

    /* With only two history slots and no available heap, return the
       protected prefix and leave the Application ACK and number pending. */
    setup(6);
    for (unsigned id = INITIAL; id <= APP; ++id)
        due_ack(id);
    if (build(DATAGRAM) || !read_word(outcome, QDG_LEN) ||
        get(DESC + QPH_COUNT) != 2 || !recorded(0, INITIAL, QPH_NONELICITING) ||
        !recorded(1, HANDSHAKE, QPH_NONELICITING) || get(CONN + C_SENT_COUNT) != 0 ||
        get(space(APP) + SP_NEXT_PN) != 9 ||
        get(space(APP) + SP_ACK_COUNT) != 1 ||
        !(get(space(APP) + SP_FLAGS) & SPF_ACK_NOW))
        return 3;

    setup(0);
    due_ack(APP);
    snapshot();
    if (build(DATAGRAM - 1) != QUIC_BUFFER_TOO_SMALL || !unchanged())
        return 4;
    if (build(DATAGRAM) != QUIC_BUFFER_TOO_SMALL || !unchanged())
        return 5;

    /* The last flight record belongs to the prepared Handshake probe. */
    setup(7);
    put(CONN + C_SENT_COUNT, RING_CAP - 1);
    put(CONN + C_FLAGS, CF_ELICIT_SENT);
    put(CONN + C_CWND, 12000);
    put(space(HANDSHAKE) + SP_FLAGS, SPF_TX | SPF_PROBE);
    put(space(APP) + SP_FLAGS, SPF_TX | SPF_PROBE);
    if (build(DATAGRAM) || get(DESC + QPH_COUNT) != 1 ||
        !recorded(0, HANDSHAKE, 0) || get(CONN + C_SENT_COUNT) != RING_CAP ||
        get(space(APP) + SP_NEXT_PN) != 9 ||
        !(get(space(APP) + SP_FLAGS) & SPF_PROBE))
        return 6;

    /* The fresh call may still send a pure ACK with a full flight ring. */
    due_ack(APP);
    if (build(DATAGRAM) || get(DESC + QPH_COUNT) != 2 ||
        !recorded(1, APP, QPH_NONELICITING) || get(CONN + C_SENT_COUNT) != RING_CAP)
        return 7;
    return 0;
}

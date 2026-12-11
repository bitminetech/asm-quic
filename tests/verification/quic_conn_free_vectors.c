#include "quic_conn_free_layout.h"

typedef unsigned char Byte;
typedef unsigned long long Word;

enum {
    CONN = 4096, STREAM = 8192, HEAP = 16384,
    HEAP_ORDER = 16, RING_ORDER = 11, SMALL_HEAP_ORDER = 12,
    RING = HEAP + HB_HEADER,
    RING_CAP = ((1U << RING_ORDER) - HB_HEADER) / SR_SIZE,
    DESCRIPTOR = RING + SR_SIZE * RING_CAP,
    GUARD = HEAP + (1U << RING_ORDER)
};
_Static_assert(ST_FIXED <= CONN && CONN + C_SIZE <= STREAM &&
               STREAM + S_SIZE <= HEAP, "fixture state parts must be disjoint");
static _Alignas(16) Byte state[HEAP + (1U << HEAP_ORDER)];

extern Word quic_conn_new(Byte *, const Word *, Word *);
extern Word quic_conn_free(Byte *, const Word *);
extern Word quic_history_reserve(Byte *, const Word *);

static void put(Word off, Word value)
{
    for (unsigned i = 0; i < 8; ++i)
        state[off + i] = (Byte)(value >> (8 * i));
}

static Word get(Word off)
{
    Word value = 0;
    for (unsigned i = 0; i < 8; ++i)
        value |= (Word)state[off + i] << (8 * i);
    return value;
}

static void initialize(unsigned order)
{
    for (Word off = 0; off < sizeof state; off += 8)
        put(off, 0);
    put(ST_SIZE, HEAP + (1ULL << order));
    put(ST_CONN_OFF, CONN);
    put(ST_CONN_COUNT, 1);
    put(ST_STREAM_OFF, STREAM);
    put(ST_STREAM_COUNT, 1);
    put(ST_CONFIG + QUIC_CFG_SENT, 8);
    put(ST_HEAP_OFF, HEAP);
    put(ST_HEAP_SIZE, 1ULL << order);
    for (unsigned i = 0; i < 64; ++i)
        put(ST_HEAP_FREE + i * 8, ~0ULL);
    put(ST_HEAP_FREE + 8 * order, 0);
    put(HEAP + HB_ORDER, (Word)order | (1ULL << 32));
    put(HEAP + HB_NEXT, ~0ULL);
    put(HEAP + HB_PREV, ~0ULL);
}

static int whole_heap_free(void)
{
    for (unsigned i = 0; i < 64; ++i)
        if (get(ST_HEAP_FREE + 8 * i) != (i == HEAP_ORDER ? 0 : ~0ULL))
            return 0;
    return get(ST_HEAP_USED) == 0 &&
           get(HEAP + HB_ORDER) == (HEAP_ORDER | (1ULL << 32));
}

static int create(Word *result)
{
    const Word role = 0;
    return quic_conn_new(state, &role, result) == QUIC_OK;
}

static int cleaned(void)
{
    return !state[CONN + C_USED] && !get(CONN + C_TLS) &&
           !get(CONN + C_SENT) && !get(CONN + C_TOKEN) &&
           get(CONN + C_STREAM_HEAD) == ~0ULL;
}

int run(void)
{
    const Word offset = CONN;
    const Word reserve[] = { CONN, 1 };
    Word result = 0;

    initialize(HEAP_ORDER);
    /* The partially initialized slot has no ring to inspect. */
    state[CONN + C_USED] = 1;
    put(CONN + C_STREAM_HEAD, ~0ULL);
    put(CONN + C_SENT_CAP, ~0ULL);
    if (quic_conn_free(state, &offset) != QUIC_OK ||
        !cleaned() || !whole_heap_free())
        return 1;

    if (!create(&result) || result != CONN ||
        get(CONN + C_SENT) != RING || get(CONN + C_SENT_CAP) != RING_CAP ||
        get(DESCRIPTOR + QPH_OFFSET) || get(DESCRIPTOR + QPH_CAP) ||
        get(DESCRIPTOR + QPH_COUNT))
        return 2;
    if (quic_history_reserve(state, reserve) != QUIC_OK)
        return 3;
    const Word history = get(DESCRIPTOR + QPH_OFFSET);
    const Word used = get(ST_HEAP_USED);
    if (!history || history == RING || !get(DESCRIPTOR + QPH_CAP) ||
        get(DESCRIPTOR + QPH_COUNT))
        return 4;

    /* An allocated history with count zero still owns its heap block. */
    if (quic_conn_free(state, &offset) != QUIC_OK ||
        !cleaned() || !whole_heap_free())
        return 5;

    /* Reuse the same dirty ring and leave the replacement history empty. */
    if (!create(&result) || result != CONN || get(CONN + C_SENT) != RING ||
        get(DESCRIPTOR + QPH_OFFSET) || get(DESCRIPTOR + QPH_CAP) ||
        get(DESCRIPTOR + QPH_COUNT) || get(ST_HEAP_USED) >= used)
        return 6;
    if (quic_conn_free(state, &offset) != QUIC_OK ||
        !cleaned() || !whole_heap_free())
        return 7;

    /* Release a history with a record and unlink a real stream slot. */
    if (!create(&result) || result != CONN ||
        quic_history_reserve(state, reserve) != QUIC_OK)
        return 8;
    const Word occupied = get(DESCRIPTOR + QPH_OFFSET);
    if (!occupied)
        return 9;
    put(occupied + QPH_PN, 1);
    put(occupied + QPH_TIME, 1234);
    put(occupied + QPH_INFO, 0);
    put(DESCRIPTOR + QPH_COUNT, 1);
    put(CONN + C_STREAM_HEAD, 0);
    state[STREAM + S_USED] = 1;
    put(STREAM + S_CONN, 0);
    put(STREAM + S_NEXT, ~0ULL);
    if (quic_conn_free(state, &offset) != QUIC_OK ||
        !cleaned() || !whole_heap_free() || state[STREAM + S_USED])
        return 10;

    /* Only a sent ring fits. Its stale descriptor names a separate live
       allocation, so constructor rollback must never act on the old owner. */
    initialize(SMALL_HEAP_ORDER);
    put(ST_HEAP_FREE + 8 * SMALL_HEAP_ORDER, ~0ULL);
    put(ST_HEAP_FREE + 8 * RING_ORDER, 0);
    put(ST_HEAP_USED, 1ULL << RING_ORDER);
    put(HEAP + HB_ORDER, RING_ORDER | (1ULL << 32));
    put(GUARD + HB_ORDER, RING_ORDER);
    put(GUARD + HB_HEADER, 0x41a9bcULL);
    put(DESCRIPTOR + QPH_OFFSET, GUARD + HB_HEADER);
    put(DESCRIPTOR + QPH_CAP, 5);
    put(DESCRIPTOR + QPH_COUNT, 1);
    if (!create(&result) || result || !cleaned() ||
        get(ST_DRBG_COUNT) != 1 || get(ST_HEAP_USED) != (1ULL << RING_ORDER) ||
        get(ST_HEAP_FREE + 8 * RING_ORDER) != 0 ||
        get(ST_HEAP_FREE + 8 * SMALL_HEAP_ORDER) != ~0ULL ||
        get(HEAP + HB_ORDER) != (RING_ORDER | (1ULL << 32)) ||
        get(GUARD + HB_ORDER) != RING_ORDER ||
        get(GUARD + HB_HEADER) != 0x41a9bcULL ||
        get(DESCRIPTOR + QPH_OFFSET) || get(DESCRIPTOR + QPH_CAP) ||
        get(DESCRIPTOR + QPH_COUNT))
        return 11;
    return 0;
}

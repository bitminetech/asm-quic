#include "quic_history_reserve_layout.h"

typedef unsigned long long Word;
typedef unsigned char Byte;
enum { CONN = 4096, HEAP = 16384, HEAP_BYTES = 65536, RING_ORDER = 10 };
enum { RING = HEAP + HB_HEADER, RING_CAP = ((1 << RING_ORDER) - HB_HEADER) / SR_SIZE };
enum { DESC = RING + RING_CAP * SR_SIZE };
static _Alignas(16) Byte state[HEAP + HEAP_BYTES];
static Byte saved[sizeof state];

extern Word quic_history_reserve(Byte *, const Word *);

static void put(Word off, Word val)
{
    for (unsigned i = 0; i < 8; ++i)
        state[off + i] = (Byte)(val >> (8 * i));
}

static Word get(Word off)
{
    Word val = 0;
    for (unsigned i = 0; i < 8; ++i)
        val |= (Word)state[off + i] << (8 * i);
    return val;
}

static void snapshot(void)
{
    for (Word i = 0; i < sizeof state; ++i)
        saved[i] = state[i];
}

static int preserved(void)
{
    for (Word i = 0; i < sizeof state; ++i)
        if (state[i] != saved[i])
            return 0;
    return 1;
}

static Word reserve(Word slots)
{
    const Word request[] = { CONN, slots };
    return quic_history_reserve(state, request);
}

static void record(Word index, Word time, Word flags)
{
    const Word off = RING + ((6 + index) % RING_CAP) * SR_SIZE;
    put(off + SR_TIME, time);
    put(off + SR_INFO, flags << 24);
}

static Word entry_info(Word index)
{
    return (index % 3) | (index == 4 || index == 6 ? QPH_ACKED : 0);
}

static void history(Word time, Word index)
{
    const Word off = get(DESC + QPH_OFFSET) + index * QPH_ENTRY_SIZE;
    put(off + QPH_TIME, time);
    put(off + QPH_PN, 300 + index);
    put(off + QPH_INFO, entry_info(index));
}

static int retained(Word index, Word old_index, Word time)
{
    const Word off = get(DESC + QPH_OFFSET) + index * QPH_ENTRY_SIZE;
    return get(off + QPH_TIME) == time &&
           get(off + QPH_PN) == 300 + old_index &&
           get(off + QPH_INFO) == entry_info(old_index);
}

int run(void)
{
    const Word times[] = {9, 19, 20, 25, 30, 30, 31, 40, 50, 65};
    put(ST_SIZE, sizeof state);
    put(ST_HEAP_OFF, HEAP);
    put(ST_HEAP_SIZE, HEAP_BYTES);
    put(ST_HEAP_USED, 1 << RING_ORDER);
    put(HEAP + HB_ORDER, RING_ORDER);
    for (unsigned i = 0; i < 64; ++i) {
        put(ST_HEAP_FREE + i * 8, ~0ULL);
        if (i >= RING_ORDER && i < 16) {
            const Word block = 1ULL << i;
            put(ST_HEAP_FREE + i * 8, block);
            put(HEAP + block + HB_ORDER, i | (1ULL << 32));
            put(HEAP + block + HB_NEXT, ~0ULL);
            put(HEAP + block + HB_PREV, ~0ULL);
        }
    }
    put(CONN + C_SENT, RING);
    put(CONN + C_SENT_CAP, RING_CAP);
    put(CONN + C_SENT_HEAD, 6);
    put(CONN + C_SENT_COUNT, 4);
    put(CONN + C_RTT_FIRST, ~0ULL);
    record(0, 19, SRF_LIVE);
    record(1, 25, SRF_ELICIT);
    record(2, 30, SRF_LIVE | SRF_ELICIT);
    record(3, 50, SRF_LIVE | SRF_ELICIT);

    snapshot();
    if (reserve(0) || !preserved())
        return 1;
    if (reserve(10) || get(DESC + QPH_CAP) != 10 ||
        !get(DESC + QPH_OFFSET) || get(DESC + QPH_COUNT))
        return 2;
    for (Word i = 0; i < 10; ++i)
        history(times[i], i);
    put(DESC + QPH_COUNT, 10);

    const Word original = get(DESC + QPH_OFFSET);
    snapshot();
    if (reserve(2000) != QUIC_BUFFER_TOO_SMALL || !preserved())
        return 3;
    if (reserve(~0ULL) != QUIC_BUFFER_TOO_SMALL || !preserved())
        return 4;
    /* First RTT is unset. Keep both entries at the oldest live send time. */
    if (reserve(3) || get(DESC + QPH_OFFSET) != original ||
        get(DESC + QPH_COUNT) != 6 || get(DESC + QPH_CAP) != 10)
        return 5;
    for (Word i = 0; i < 6; ++i)
        if (!retained(i, i + 4, times[i + 4]))
            return 6;
    snapshot();
    if (reserve(4) || !preserved())
        return 7;

    /* The first RTT timestamp may be newer than the oldest live send. */
    put(CONN + C_RTT_FIRST, 50);
    if (reserve(8) || get(DESC + QPH_OFFSET) == original ||
        get(DESC + QPH_COUNT) != 6 || get(DESC + QPH_CAP) != 20 ||
        get(ST_HEAP_USED) != (1 << RING_ORDER) + 512)
        return 8;
    for (Word i = 0; i < 6; ++i)
        if (!retained(i, i + 4, times[i + 4]))
            return 9;

    record(2, 30, SRF_ELICIT);
    record(3, 50, SRF_LIVE);
    if (reserve(17) || get(DESC + QPH_COUNT) || get(DESC + QPH_CAP) != 20)
        return 10;
    put(CONN + C_SENT_COUNT, 0);
    history(65, 0);
    put(DESC + QPH_COUNT, 1);
    if (reserve(20) || get(DESC + QPH_COUNT) || get(DESC + QPH_CAP) != 20)
        return 11;
    return 0;
}

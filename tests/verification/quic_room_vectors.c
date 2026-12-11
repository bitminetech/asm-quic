typedef unsigned long long Word;

#if defined(__APPLE__)
extern Word quic_room(const Word actions[3], const Word *reserve, Word *result) __asm("quic_room");
int main(void)
#else
extern Word quic_room(const Word actions[3], const Word *reserve, Word *result);
int run(void)
#endif
{
    static const struct {
        Word size;
        Word count;
        Word reserve;
        Word room;
    } vectors[] = {
        {24, 0, 0, 0},
        {24, 0, 24, 0},
        {47, 0, 24, 0},
        {48, 0, 24, 0},
        {49, 0, 24, 1},
        {128, 80, 24, 0},
        {128, 79, 24, 1},
        {128, 79, 0, 25},
        {~0ULL, 0, 24, ~0ULL - 48},
    };
    for (unsigned i = 0; i < sizeof vectors / sizeof vectors[0]; ++i) {
        Word list[] = {vectors[i].size, 24, vectors[i].count};
        Word reserve = vectors[i].reserve;
        Word guarded[] = {0x10e3ac084a452089ULL, 0x76b1c3e458a0221fULL, 0xf0a53276b4ecc721ULL};
        Word status = quic_room(list, &reserve, &guarded[1]);
        if (status || guarded[1] != vectors[i].room || list[0] != vectors[i].size ||
            list[1] != 24 || list[2] != vectors[i].count || reserve != vectors[i].reserve ||
            guarded[0] != 0x10e3ac084a452089ULL || guarded[2] != 0xf0a53276b4ecc721ULL)
            return (int)i + 1;
    }
    return 0;
}

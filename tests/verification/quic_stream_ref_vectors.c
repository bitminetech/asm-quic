typedef unsigned long long word;

extern word quic_stream_ref(const word *, const unsigned *, const word *,
                            unsigned char *);

static const word extra_kinds[] = {7, 8, 4, 0xfedcba9876543207ULL};
static const unsigned generations[] = {0, 65535, 65536, 0x89abcdefu, ~0u};
static const word slots[] = {
    0, 1048575, 0x100000000ULL, 0x76543210fedcba98ULL, ~0ULL
};

static int check(word count, word kind, unsigned generation, word slot,
                 word poison) {
    _Alignas(8) word packet[22];
    _Alignas(8) word kind_buffer[3] = {11, kind, 12};
    _Alignas(8) word index_buffer[3] = {21, slot, 22};
    _Alignas(8) unsigned generation_buffer[4] = {30, 31, generation, 32};
    word before[22];

    /* The first and last words guard the 20-word packet. */
    for (unsigned word_index = 0; word_index < 22; ++word_index) {
        const word value = word_index == 7
            ? count
            : (0x2132435465768798ULL * word_index) ^ poison;
        before[word_index] = packet[word_index] = value;
    }

    if (quic_stream_ref(kind_buffer + 1, generation_buffer + 2, index_buffer + 1,
                        (unsigned char *)(packet + 1)) != 0)
        return 1;
    if (kind_buffer[0] != 11 || kind_buffer[1] != kind || kind_buffer[2] != 12 ||
        index_buffer[0] != 21 || index_buffer[1] != slot || index_buffer[2] != 22)
        return 2;
    if (generation_buffer[0] != 30 || generation_buffer[1] != 31 ||
        generation_buffer[2] != generation || generation_buffer[3] != 32)
        return 3;

    const word header = (kind & 255ULL) | ((generation & 65535ULL) << 16)
                      | (slot << 32);
    before[7] = count + 1;
    before[9 + count * 2] = header;
    before[10 + count * 2] = 0;
    for (unsigned word_index = 0; word_index < 22; ++word_index)
        if (packet[word_index] != before[word_index])
            return 4;

    return 0;
}

int run(void) {
    for (unsigned count = 0; count < 6; ++count)
        for (unsigned kind_case = 0; kind_case < 260; ++kind_case)
            for (unsigned generation_case = 0; generation_case < 5; ++generation_case)
                for (unsigned slot_case = 0; slot_case < 5; ++slot_case)
                    for (unsigned prior_case = 0; prior_case < 2; ++prior_case) {
                        const word kind = kind_case < 256
                            ? kind_case : extra_kinds[kind_case - 256];
                        const int result = check(count, kind, generations[generation_case],
                                                 slots[slot_case], prior_case ? ~0ULL : 0);
                        if (result != 0)
                            return result;
                    }
    return 0;
}

int main(void) {
    return run();
}

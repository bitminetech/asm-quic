/* Exercise each short size and the full-size boundary with nonzero old contents. */
typedef unsigned long long u64;
extern u64 quic_shell_init(void *);

int run(void) {
    u64 storage[36], original[36];
    for (u64 size = 8; size <= 272; ++size) {
        for (int j = 0; j < 16; ++j) {
            for (int i = 0; i < 36; ++i)
                storage[i] = 0x897fea3d49369521ULL * (1 + j + size + i);
            storage[1] = size;
            for (int i = 0; i < 36; ++i) original[i] = storage[i];
            if (quic_shell_init(storage + 1) != (size < 176)) return 1;
            for (int i = 0; i < 36; ++i)
                if (storage[i] != (size >= 176 && i == 2 ? 0 : original[i])) return 2;
        }
    }
    return 0;
}

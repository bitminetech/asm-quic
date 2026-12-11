typedef unsigned long long word;
extern word quic_check_addr(const word addr[4], word *valid);
static const word cases[][3] = {
    {4,0,1}, {6,443,1}, {4,65535,1}, {6,65535,1}, {4,65536,0}, {6,65536,0},
    {6,~0ULL,0}, {4,0x8000000000000000ULL,0}, {0,0,0}, {2,65535,0},
    {5,443,0}, {0x100000004ULL,443,0}, {~0ULL,~0ULL,0}
};

int run(void) {
    for (unsigned i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
        for (unsigned j = 0; j < 2; ++j) {
            const word ip = j ? 0x0123456789abcdefULL : 0;
            word addr[] = {cases[i][0], cases[i][1], ip, ~ip};
            word out[] = {~0ULL, ~0ULL, ~0ULL};
            if (quic_check_addr(addr, &out[1]) || out[1] != cases[i][2]) return i + 1;
            if (out[0] != ~0ULL || out[2] != ~0ULL) return 32 + i;
            if (addr[0] != cases[i][0] || addr[1] != cases[i][1] ||
                addr[2] != ip || addr[3] != ~ip) return 64 + i;
        }
    }
    return 0;
}

int main(void) { return run(); }

/* Linux native sockaddr encoding, all 16-bit ports and both address families. */
typedef unsigned long long u64;
typedef unsigned char byte;
extern u64 quic_shell_sockaddr(const u64 *, u64 *, u64 *);

int run(void) {
    const u64 guard = 0x8fa44d3c11223355ULL;
    for (u64 family = 4; family <= 6; family += 2)
    for (u64 port = 0; port < 65536; ++port) {
        u64 first = guard * (port + 1), last = ~first;
        u64 input[4] = {family, port, first, last};
        u64 out[6], length[3] = {guard, port + 1, guard};
        for (int i = 0; i < 6; ++i) out[i] = guard;
        if (quic_shell_sockaddr(input, out + 1, length + 1)) return 1;
        if (input[0] != family || input[1] != port || input[2] != first || input[3] != last)
            return 2;
        if (out[0] != guard || out[5] != guard || length[0] != guard || length[2] != guard)
            return 3;
        if (length[1] != (family == 4 ? 16 : 28)) return 4;
        byte *p = (byte *)(out + 1), *ip = (byte *)(input + 2);
        if (p[0] != (family == 4 ? 2 : 10) || p[1] || p[2] != (port >> 8) ||
            p[3] != (byte)port) return 5;
        for (int i = 4; i < 32; ++i) {
            int start = family == 4 ? 4 : 8, end = family == 4 ? 8 : 24;
            byte b = i >= start && i < end ? ip[i - start] : 0;
            if (p[i] != b) return 6;
        }
    }
    return 0;
}

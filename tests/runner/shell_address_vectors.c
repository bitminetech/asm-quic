/* Linux decoding, including arbitrary native padding, scope and flow information. */
typedef unsigned long long u64;
typedef unsigned char byte;
extern u64 quic_shell_address(const u64 *, u64 *);

int run(void) {
    const u64 guard = 0xb35917ca4bd3315dULL;
    for (u64 family = 4; family <= 6; family += 2)
    for (u64 port = 0; port < 65536; ++port) {
        u64 input[4], copy[4], output[6];
        for (int i = 0; i < 4; ++i) input[i] = guard * (i + 1 + port);
        for (int i = 0; i < 6; ++i) output[i] = guard;
        byte *src = (byte *)input;
        src[0] = family == 4 ? 2 : 10;
        src[1] = 0;
        src[2] = (byte)(port >> 8);
        src[3] = (byte)port;
        for (int i = 0; i < 4; ++i) copy[i] = input[i];
        if (quic_shell_address(input, output + 1)) return 1;
        for (int i = 0; i < 4; ++i) if (copy[i] != input[i]) return 2;
        if (output[0] != guard || output[5] != guard) return 3;
        if (output[1] != family || output[2] != port) return 4;
        for (int i = 0; i < 16; ++i) {
            byte expected = family == 6 ? src[i + 8] : i < 4 ? src[i + 4] : 0;
            if (((byte *)(output + 3))[i] != expected) return 5;
        }
    }
    return 0;
}

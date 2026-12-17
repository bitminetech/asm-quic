/* The provider checks the native ABI and dirties the unused return bits. */
typedef unsigned long long u64;
extern u64 quic_shell_fcntl(const u64 *, u64 *);
static u64 fd, command, value, code, calls, bad;

u64 respond(u64 socket, u64 cmd, u64 arg
#if defined(__x86_64__)
            , unsigned vector_count
#endif
) {
    ++calls;
    if (socket != fd || cmd != command || arg != value) bad = 1;
#if defined(__x86_64__)
    if (vector_count) bad = 1;
#endif
    return 0xdeadbeef00000000ULL | code;
}

int run(void) {
    const u64 fds[] = {0, 7, 0x7fffffff};
    for (unsigned i = 0; i < 12; ++i) {
        fd = fds[i / 4];
        command = (i & 2) ? 4 : 2;
        value = (i & 2) ? 4 : 1;
        code = (i & 1) ? 0xffffffffU : 0;
        u64 request[] = {fd, command, value};
        u64 out[] = {42, ~0ULL, 43};
        calls = bad = 0;
        if (quic_shell_fcntl(request, out + 1) || bad || calls != 1) return 1;
        if (out[0] != 42 || out[1] != code || out[2] != 43) return 2;
        if (request[0] != fd || request[1] != command || request[2] != value) return 3;
    }
    return 0;
}

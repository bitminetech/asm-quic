/* Exercise every occupancy and every combination of provider failures. */
typedef unsigned long long u64;
extern u64 quic_shell_close(u64 *);
#if defined(TEST_WINDOWS) && defined(__x86_64__)
#define NATIVE __attribute__((ms_abi))
#else
#define NATIVE
#endif

#if defined(TEST_LINUX)
#if defined(__x86_64__)
#define SOCKET 41
#define FCNTL 72
static long system3(long op, long x, long y, long z) {
    __asm__ volatile("syscall" : "+a"(op) : "D"(x), "S"(y), "d"(z) : "rcx", "r11", "memory");
    return op;
}
#else
#define SOCKET 198
#define FCNTL 25
#if defined(__aarch64__)
#define ARG "x0"
#define SECOND "x1"
#define THIRD "x2"
#define NR "x8"
#define TRAP "svc #0"
#else
#define ARG "a0"
#define SECOND "a1"
#define THIRD "a2"
#define NR "a7"
#define TRAP "ecall"
#endif
static long system3(long op, long x, long y, long z) {
    register long a __asm__(ARG) = x, b __asm__(SECOND) = y, c __asm__(THIRD) = z;
    register long n __asm__(NR) = op;
    __asm__ volatile(TRAP : "+r"(a) : "r"(b), "r"(c), "r"(n) : "memory");
    return a;
}
#endif
#define CALLS 0
#else
#ifdef TEST_WINDOWS
#define CALLS 2
#define FD(i) (0x54321000abcdef01ULL + (i))
#else
#define CALLS 1
#define FD(i) (11ULL + (i))
#endif
static volatile unsigned calls, bad, failures;
static u64 next_result(void) {
    unsigned i = calls++;
    return 0xdeadbeef00000000ULL | ((failures >> (i & 31)) & 1 ? 0xffffffffU : 0);
}
NATIVE u64 provider_close(u64 fd) {
    if (calls % CALLS || fd != FD(calls / CALLS)) ++bad;
    return next_result();
}
#ifdef TEST_WINDOWS
NATIVE u64 provider_cleanup(void) {
    if (!(calls & 1)) ++bad;
    return next_result();
}
#endif
#endif

int run(void) {
    for (unsigned count = 0; count <= 4; ++count) {
        for (unsigned mask = 0; mask < (1U << (CALLS * count)); ++mask) {
            u64 storage[24], expected[24];
            for (unsigned j = 0; j < 24; ++j) storage[j] = 0xcdef012387654321ULL + j;
            storage[1] = 176;
            storage[2] = count;
#if !defined(TEST_LINUX)
            failures = mask;
            calls = bad = 0;
#endif
            for (unsigned i = 0; i < count; ++i) {
#if defined(TEST_LINUX)
                long fd = system3(SOCKET, 2, 2, 0);
                if (fd < 0) return 1;
                storage[3+5*i] = fd;
#else
                storage[3+5*i] = FD(i);
#endif
            }
            for (unsigned j = 0; j < 24; ++j) expected[j] = storage[j];
            expected[2] = 0;
            for (unsigned i = 0; i < count; ++i) {
#if defined(TEST_LINUX)
                expected[4+5*i] = 0;
#elif defined(TEST_MACOS)
                expected[4+5*i] = (expected[4+5*i] & 0xffffffff00000000ULL) |
                                   ((mask >> i) & 1 ? 0xffffffffU : 0);
#else
                expected[4+5*i] = ((mask >> (2*i)) & 1 ? 0xffffffffULL : 0) |
                                   ((mask >> (2*i+1)) & 1 ? 0xffffffff00000000ULL : 0);
#endif
            }
            for (unsigned repeat = 0; repeat < 2; ++repeat) {
                if (quic_shell_close(storage+1)) return 2;
                for (unsigned j = 0; j < 24; ++j)
                    if (storage[j] != expected[j]) return 3;
#if defined(TEST_LINUX)
                for (unsigned i = 0; i < count; ++i)
                    if (system3(FCNTL, storage[3+5*i], 1, 0) != -9) return 4;
#else
                if (calls != count * CALLS || bad) return 5;
#endif
            }
        }
    }
    return 0;
}

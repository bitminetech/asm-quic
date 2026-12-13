typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_cid_put(const byte *, const word *, word *);
static int check(const byte *p, word n) {
    const word marker = 0x159ace02468bdf37ULL;
    word length[3] = {marker,n,marker};
    word out[6];
    for (unsigned j = 0; j < 6; ++j) out[j] = marker;
    if (quic_cid_put(p, length + 1, out + 1)) return 1;
    if (out[0] != marker || out[5] != marker || out[1] != n) return 2;
    if (length[0] != marker || length[1] != n || length[2] != marker) return 3;
    const byte *stored = (const byte *)(out + 2);
    for (unsigned j = 0; j < 24; ++j)
        if (stored[j] != (j < n ? p[j] : 0)) return 4;
    return 0;
}
int run(void) {
    _Alignas(64) byte data[80];
    for (unsigned n = 0; n <= 20; ++n)
        for (unsigned shift = 0; shift < 8; ++shift)
            for (unsigned seed = 0; seed < 16; ++seed) {
                for (unsigned i = 0; i < 80; ++i)
                    data[i] = (byte)(i * 239 + seed * 61);
                int result = check(data + 8*shift, n);
                if (result) return result;
                for (unsigned i = 0; i < 80; ++i)
                    if (data[i] != (byte)(i * 239 + seed * 61)) return 5;
            }
    return 0;
}
#ifdef __APPLE__
#include <sys/mman.h>
#include <unistd.h>
int main(void) {
    int result = run();
    if (result) return result;
    const long page = sysconf(_SC_PAGESIZE);
    byte *base = mmap(0, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (base == MAP_FAILED || mprotect(base + page, page, PROT_NONE)) return 6;
    for (unsigned i = 0; i < 24; ++i) base[page-24+i] = (byte)(i*13);
    if (mprotect(base, page, PROT_READ)) return 7;
    for (unsigned n = 0; n <= 20; ++n) {
        result = check(base + page - ((n + 7) & ~7u), n);
        if (result) return result;
    }
    return munmap(base, 2 * page);
}
#endif

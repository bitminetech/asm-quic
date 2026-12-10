#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
typedef uint64_t (*decoder)(const unsigned char *, const uint64_t *, uint64_t *);

static void check(decoder decode, const unsigned char *wire, uint64_t available, uint64_t width, uint64_t value) {
    _Alignas(8) uint64_t out[4] = {0x102, 0x304, 0x506, 0x708};
    uint64_t status = decode(wire, &available, out + 1);
    if (out[0] != 0x102 || out[3] != 0x708 || status != (available < width ? 2 : 0) ||
        out[1] != (status == 2 ? 0x304 : width) || out[2] != (status == 2 ? 0x506 : value)) {
        fprintf(stderr, "width=%" PRIu64 " extent=%" PRIu64 " value=%" PRIx64 " status=%" PRIu64 "\n",
                width, available, value, status);
        exit(1);
    }
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    unsigned char *code = mmap(NULL, page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (code == MAP_FAILED) return 2;
    FILE *file = fopen(argv[1], "rb");
    if (!file) return 2;
    size_t size = fread(code, 1, page, file);
    fclose(file);
    if (size < 60 || size > 88) return 2;
    __builtin___clear_cache((char *)code, (char *)code + size);
    if (mprotect(code, page, PROT_READ | PROT_EXEC) != 0) return 2;
    decoder decode = (decoder)(void *)code;
    unsigned char *wirePages = mmap(NULL, page * 2, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (wirePages == MAP_FAILED || mprotect(wirePages + page, page, PROT_NONE) != 0) return 2;
    check(decode, wirePages + page, 0, 8, 0);
    unsigned char *wire = wirePages + page - 8;
    uint64_t seed = 0x9e3779b97f4a7c15ULL;
    unsigned cases = 1;
    for (unsigned tag = 0; tag < 4; ++tag) {
        unsigned width = 1u << tag;
        uint64_t mask = UINT64_MAX >> (66 - 8 * width);
        for (unsigned v = 0; v < 1024; ++v) {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            uint64_t value = v == 0 ? 0 : v == 1 ? 1 : v == 2 ? mask : seed & mask;
            memset(wire, 0xCC, 8);
            for (unsigned i = 0; i < width; ++i)
                wire[i] = (unsigned char)(value >> (8 * (width - 1 - i)));
            wire[0] |= (unsigned char)(tag << 6);
            for (uint64_t extent = 0; extent <= 8; ++extent) {
                check(decode, wire, extent, width, value);
                ++cases;
            }
        }
    }
    printf("PASS %u focused exact-byte decoder cases\n", cases);
    return 0;
}

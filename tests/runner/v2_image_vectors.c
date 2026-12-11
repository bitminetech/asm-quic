#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef uint64_t (*decoder)(const unsigned char *, const uint64_t *, uint64_t *);

static const uint64_t sentinel[] = {UINT64_C(0x102), UINT64_C(0x304), UINT64_C(0x506),
                                    UINT64_C(0x708), UINT64_C(0x90a)};

static void check(decoder decode, const unsigned char *wire, uint64_t extent,
                  unsigned width, uint64_t first, uint64_t second) {
    uint64_t out[5];
    memcpy(out, sentinel, sizeof(out));
    uint64_t available = extent;
    uint64_t status = decode(wire, &available, out + 1);
    uint64_t expected = extent < width ? 2 : 0;
    if (status != expected || available != extent || out[0] != sentinel[0] ||
        out[4] != sentinel[4] ||
        (expected == 2 && memcmp(out, sentinel, sizeof(out)) != 0) ||
        (expected == 0 && (out[1] != first || out[2] != second || out[3] != width))) {
        fprintf(stderr, "width %u extent %" PRIu64 " status %" PRIu64 " expected %" PRIu64 "\n",
                width, extent, status, expected);
        exit(1);
    }
}

static void encode(unsigned char *wire, unsigned tag, uint64_t value) {
    unsigned width = 1u << tag;
    /* ETHLIB Varint packing puts the width selector in the first two bits. */
    for (unsigned j = 0; j < width; ++j)
        wire[j] = (unsigned char)(value >> (8 * (width - 1 - j)));
    wire[0] |= (unsigned char)(tag << 6);
}

static uint64_t value(unsigned width, unsigned i, uint64_t *seed) {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    uint64_t mask = UINT64_MAX >> (66 - 8 * width);
    switch (i) {
    case 0: return 0;
    case 1: return 1;
    case 2: return mask;
    default: return *seed & mask;
    }
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    char *end;
    errno = 0;
    unsigned long offset = strtoul(argv[2], &end, 0);
    if (errno || *end || end == argv[2]) return 2;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    FILE *file = fopen(argv[1], "rb");
    if (!file || fseek(file, 0, SEEK_END) != 0) return 2;
    long length = ftell(file);
    if (length <= 0 || length > 1024 * 1024 || offset >= (unsigned long)length ||
        fseek(file, 0, SEEK_SET) != 0) return 2;
    size_t size = (size_t)length;
    size_t mapped = (size + page - 1) / page * page;
    unsigned char *code = mmap(NULL, mapped, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (code == MAP_FAILED || fread(code, 1, size, file) != size || fclose(file) != 0) return 2;
    __builtin___clear_cache((char *)code, (char *)code + size);
    if (mprotect(code, mapped, PROT_READ | PROT_EXEC) != 0) return 2;
    decoder decode = (decoder)(void *)(code + offset);
    unsigned char *pages = mmap(NULL, page * 2, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (pages == MAP_FAILED || mprotect(pages + page, page, PROT_NONE) != 0) return 2;

    check(decode, pages + page, 0, 1, 0, 0);
    unsigned cases = 1;
    uint64_t seed = UINT64_C(0x9e3779b97f4a7c15);
    for (unsigned a = 0; a < 4; ++a) {
        unsigned firstWidth = 1u << a;
        for (unsigned b = 0; b < 4; ++b) {
            unsigned secondWidth = 1u << b;
            unsigned consumed = firstWidth + secondWidth;
            for (unsigned i = 0; i < 128; ++i) {
                uint64_t first = value(firstWidth, i, &seed);
                uint64_t second = value(secondWidth, i, &seed);
                for (unsigned window = 8; window <= 24; window += 8) {
                    unsigned char *wire = pages + page - window;
                    unsigned char before[24];
                    memset(before, 0xcc, sizeof(before));
                    encode(before, a, first);
                    encode(before + firstWidth, b, second);
                    memcpy(wire, before, window);
                    if (mprotect(pages, page, PROT_READ) != 0) return 2;
                    for (uint64_t extent = 0; extent <= window; ++extent) {
                        check(decode, wire, extent, consumed, first, second);
                        if (memcmp(wire, before, window) != 0) return 1;
                        ++cases;
                    }
                    if (mprotect(pages, page, PROT_READ | PROT_WRITE) != 0) return 2;
                }
            }
        }
    }
    printf("PASS %u focused exact-byte pair decoder cases\n", cases);
    return 0;
}

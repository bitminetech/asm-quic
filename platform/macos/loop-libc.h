/* Standard C declarations used by tests/shell/loop.c when cross-compiling
 * the macOS test with the pinned LLVM compiler and no target SDK. */
#include <stddef.h>
int printf(const char *, ...);
_Noreturn void exit(int);
void *malloc(size_t);
void *calloc(size_t, size_t);
void free(void *);
char *getenv(const char *);
void *memcpy(void *, const void *, size_t);
void *memmove(void *, const void *, size_t);
void *memset(void *, int, size_t);
int memcmp(const void *, const void *, size_t);

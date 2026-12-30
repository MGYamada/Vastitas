/* A separate untimed link counts calls from the generated runtime or C
   benchmark. The host allocator, compiler and kernel are outside this scope. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t requests, allocated, copies, copied;
static void charge(size_t n) {
    requests++;
    allocated += n;
}
void *count_malloc(size_t size) {
    charge(size);
    return malloc(size);
}
void count_copy(void *dst, const void *src, size_t size, _Bool vol) {
    (void)vol;
    copies++;
    copied += size;
    memmove(dst, src, size);
}

#ifdef VASTITAS
extern void *lean_alloc_object(size_t);
extern void *lean_alloc_small_object_core(uint32_t);
void *count_object(size_t size) {
    charge(size);
    return lean_alloc_object(size);
}
void *count_small(uint32_t size) {
    charge(size);
    return lean_alloc_small_object_core(size);
}
#endif

__attribute__((destructor)) static void report(void) {
    fprintf(stderr, "%zu %zu %zu %zu\n", requests, allocated, copies, copied);
}

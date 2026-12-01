#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern uint32_t vq_lookup2(uint32_t g, uint32_t f);

struct pair { uint32_t g, f; };

static uint64_t now_ns(void) {
    struct timespec stamp;
    if (clock_gettime(CLOCK_MONOTONIC, &stamp) != 0) exit(1);
    return (uint64_t)stamp.tv_sec * UINT64_C(1000000000) + stamp.tv_nsec;
}

static struct pair *inputs(size_t count) {
    struct pair *pairs = malloc(count * sizeof(*pairs));
    if (pairs == NULL) exit(1);
    uint32_t state = 753;
    for (size_t i = 0; i < count; ++i) {
        state = 1664525u * state + 1013904223u;
        pairs[i].g = (state >> 16) % 6;
        pairs[i].f = (state >> 8) % 6;
    }
    return pairs;
}

int main(int argc, char **argv) {
    if (argc == 1) {
        const uint32_t axis[] = {0, 1, 2, 3, 4, 5, 6, 7, UINT32_MAX};
        for (size_t g = 0; g < sizeof(axis)/sizeof(axis[0]); ++g)
            for (size_t f = 0; f < sizeof(axis)/sizeof(axis[0]); ++f)
                printf("%" PRIu32 "\n", vq_lookup2(axis[g], axis[f]));
        return 0;
    }
    if (argc != 4) return 2;
    unsigned long count = strtoul(argv[1], NULL, 10);
    unsigned long repeats = strtoul(argv[2], NULL, 10);
    int full = strcmp(argv[3], "full") == 0;
    if (count == 0 || count > (1u << 22) || repeats == 0 ||
        repeats > (1u << 26) / count || (!full && strcmp(argv[3], "prepared") != 0)) return 2;
    struct pair *pairs = full ? NULL : inputs(count);
    uint64_t sum = 0;
    uint64_t start = now_ns();
    for (unsigned long r = 0; r < repeats; ++r) {
        if (full) pairs = inputs(count);
        for (size_t i = 0; i < count; ++i) sum += vq_lookup2(pairs[i].g, pairs[i].f);
        if (full) free(pairs);
    }
    uint64_t elapsed = now_ns() - start;
    if (!full) free(pairs);
    printf("%" PRIu64 " %" PRIu64 "\n", elapsed, sum);
    return 0;
}

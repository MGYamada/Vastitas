/* Link only into the separate measurements of the transfer itself. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint64_t start_ns;

static uint64_t now_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return UINT64_C(1000000000) * (uint64_t)t.tv_sec + (uint64_t)t.tv_nsec;
}

void measure_begin(void) {
    start_ns = now_ns();
}

void measure_end(void) {
    uint64_t elapsed = now_ns() - start_ns;
    fprintf(stderr, "%" PRIu64 "\n", elapsed);
}

/* Interpose on the generated module's four allocation calls. A failed
 * table growth or payload allocation must leave existing data accessible. */
#include "runtime_abi.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

enum Fault { NONE, ARENA, TABLE, PAYLOAD };
static enum Fault fault;
static unsigned live, allocations, growths;

void *probe_calloc(size_t n, size_t width) {
    if (fault == ARENA) return NULL;
    void *p = calloc(n, width);
    if (p) ++live;
    return p;
}

void *probe_realloc(void *old, size_t bytes) {
    ++growths;
    if (fault == TABLE) return NULL;
    int fresh = !old;
    void *p = realloc(old, bytes);
    if (p && fresh) ++live;
    return p;
}

void *probe_malloc(size_t bytes) {
    assert(bytes);
    ++allocations;
    if (fault == PAYLOAD) return NULL;
    void *p = malloc(bytes);
    if (p) ++live;
    return p;
}

void probe_free(void *p) {
    if (p) {
        assert(live);
        --live;
    }
    free(p);
}

static void unchanged(VStorageArena *a) {
    VStorageStats s = vstorage_stats(a);
    assert(s.live_bytes == 8 && s.peak_bytes == 8 && s.data_allocations == 1 && !s.data_frees);
    assert(vstorage_expect(a, 0, (VStorageLayout){0,1,1,1,0}, 0, 0, VS_F64, 37, 0) == VS_OK);
    assert(live == 3);
}

int main(void) {
    fault = ARENA;
    assert(!vstorage_new(16) && !live);
    fault = NONE;
    VStorageArena *a = vstorage_new(16);
    assert(a && live == 1);

    fault = TABLE;
    assert(vstorage_allocate(a, 0, VS_F64, 1) == VS_ALLOCATION);
    assert(!allocations && live == 1);
    fault = NONE;
    assert(vstorage_allocate(a, 0, VS_F64, 1) == VS_OK);
    assert(vstorage_fill(a, 0, (VStorageLayout){0,1,1,1,0}, VS_F64, 37, 0) == VS_OK);
    unsigned before = growths;
    assert(vstorage_allocate(a, 4096, VS_F32, 0) == VS_HANDLE);
    assert(vstorage_allocate(a, 4095, VS_F32, UINT64_MAX) == VS_OVERFLOW);
    assert(vstorage_allocate(a, 4095, VS_F32, 3) == VS_ALLOCATION);
    assert(growths == before && allocations == 1);

    fault = TABLE;
    assert(vstorage_allocate(a, 4095, VS_F32, 2) == VS_ALLOCATION);
    assert(growths == before + 1 && allocations == 1);
    unchanged(a);
    fault = PAYLOAD;
    assert(vstorage_allocate(a, 4095, VS_F32, 2) == VS_ALLOCATION);
    assert(growths == before + 2 && allocations == 2);
    unchanged(a);

    /* All intervening slots must be fresh. A zero extent needs no payload. */
    for (uint32_t id = 1; id < 4095; ++id)
        assert(vstorage_allocate(a, id, VS_COMPLEX_F64, 0) == VS_OK);
    unchanged(a);
    fault = NONE;
    assert(vstorage_allocate(a, 4095, VS_F32, 2) == VS_OK);
    assert(allocations == 3 && live == 4);
    assert(vstorage_drop(a, 4095) == VS_OK);
    assert(vstorage_drop(a, 4095) == VS_HANDLE);
    assert(vstorage_allocate(a, 4095, VS_F32, 0) == VS_HANDLE);
    vstorage_close(a);
    vstorage_close(a);
    VStorageStats s = vstorage_stats(a);
    assert(s.data_allocations == 2 && s.data_frees == 2 && !s.live_bytes && s.peak_bytes == 16);
    assert(live == 2);
    vstorage_delete(a);
    assert(!live);
    puts("arena and payload allocation failures, recovery and all 4096 slots passed");
}

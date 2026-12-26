/* Test-only arena of an emitted program. It replaces the two functions that the
 * program entry calls, limits the live bytes and prints the counters at the end.
 * storage.c is compiled with vstorage_delete renamed to vstorage_free_arena. */
#include "storage.h"

#include <inttypes.h>
#include <stdio.h>

void vstorage_free_arena(VStorageArena *arena);

VStorageArena *vq_storage_new(uint64_t budget) {
    (void)budget;
    return vstorage_new(TEST_ARENA_BYTES);
}

void vstorage_delete(VStorageArena *arena) {
    vstorage_close(arena);
    const VStorageStats s = vstorage_stats(arena);
    printf("counters %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           s.data_allocations, s.data_frees, s.live_bytes, s.peak_bytes,
           s.written_bytes, s.copied_bytes, s.metadata_allocations, s.metadata_bytes);
    vstorage_free_arena(arena);
}

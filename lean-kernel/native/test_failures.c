/* Interpose on a private copy of the generated module. Each refusal happens
 * before the call. Closing the arena twice must remain harmless. */
#include "storage.h"
#include <stdio.h>
#include <stdlib.h>

static int fails(const char *operation) {
    static int calls;
    fprintf(stderr, "%s\n", operation);
    return ++calls == atoi(getenv("FAIL_AT"));
}

extern VStorageArena *original_vq_storage_new(uint64_t);
extern int32_t original_vq_storage_allocate(VStorageArena *, uint64_t, uint64_t, uint64_t);
extern int32_t original_vq_storage_fill(VStorageArena *, uint64_t, uint64_t, uint64_t,
                                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern int32_t original_vq_storage_exchange(VStorageArena *, uint64_t, uint64_t, uint64_t, uint64_t,
                                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                            uint8_t [16]);
extern int32_t original_vq_storage_drop(VStorageArena *, uint64_t);
extern void original_vstorage_delete(VStorageArena *);

VStorageArena *vq_storage_new(uint64_t budget) {
    return fails("new") ? NULL : original_vq_storage_new(budget);
}

int32_t vq_storage_allocate(VStorageArena *arena, uint64_t id, uint64_t scalar, uint64_t elements) {
    return fails("allocate") ? 1 : original_vq_storage_allocate(arena, id, scalar, elements);
}

int32_t vq_storage_fill(VStorageArena *arena, uint64_t id, uint64_t offset,
                        uint64_t rows, uint64_t columns, uint64_t leading, uint64_t transposed,
                        uint64_t scalar, uint64_t real, uint64_t imaginary) {
    return fails("fill") ? 1 : original_vq_storage_fill(arena, id, offset, rows, columns, leading,
                                                       transposed, scalar, real, imaginary);
}

int32_t vq_storage_exchange(VStorageArena *arena, uint64_t id, uint64_t offset,
                            uint64_t rows, uint64_t columns, uint64_t leading, uint64_t transposed,
                            uint64_t row, uint64_t column, uint64_t scalar, uint64_t mode, uint8_t xfer[16]) {
    static const char *const names[] = {"fill-value", "store-value", "load"};
    if (mode > 2) abort();
    return fails(names[mode]) ? 1 : original_vq_storage_exchange(arena, id, offset, rows, columns, leading,
                                                              transposed, row, column, scalar, mode, xfer);
}

int32_t vq_storage_drop(VStorageArena *arena, uint64_t id) {
    return fails("drop") ? 1 : original_vq_storage_drop(arena, id);
}

void vstorage_delete(VStorageArena *arena) {
    vstorage_close(arena);
    VStorageStats stats = vstorage_stats(arena);
    if (stats.live_bytes || stats.data_allocations != stats.data_frees) abort();
    fprintf(stderr, "delete\n");
    original_vstorage_delete(arena);
}

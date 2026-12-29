/* C control for the cell path added after #1208. Reuse the previous
 * runtime's internal layout and accounting checks in this test object. */
#include "storage.c"

static VStorageStatus exchange(VStorageArena *arena, uint64_t id, uint64_t offset, uint64_t rows,
                              uint64_t columns, uint64_t leading, uint64_t transpose, uint64_t row,
                              uint64_t column, uint64_t scalar, uint64_t op, uint8_t slot[16]) {
    if (id > UINT32_MAX) return VS_HANDLE;
    if (transpose > 1) return VS_LAYOUT;
    if (scalar > VS_COMPLEX_F32) return VS_SCALAR;
    if (!slot || op > 2 || (!op && (row || column))) return VS_OPERATION;
    VStorageLayout view = {offset, rows, columns, leading, (uint8_t)transpose};
    Prepared v;
    VStorageStatus status = typed(arena, (uint32_t)id, view, (uint8_t)scalar, &v);
    if (status != VS_OK) return status;
    if (op == 0) {
        if (!counter_fits(arena->stats.written_bytes, v.bytes)) return VS_OVERFLOW;
        if (!v.bytes) return VS_OK;
        uint64_t run = rows == leading ? v.bytes : rows * v.width;
        uint64_t runs = rows == leading ? 1 : columns;
        /* The caller aligns the slot just as the LLVM entry does. */
        for (uint64_t j = 0; j < runs; ++j)
            fill_run(v.buffer->data + offset + j * leading * v.width, run, (const Payload *)slot, v.width);
        arena->stats.written_bytes += v.bytes;
    } else {
        if (row >= v.rows || column >= v.columns) return VS_BOUNDS;
        unsigned char *p = v.buffer->data + cell(&v, row, column);
        if (op == 1) {
            if (!counter_fits(arena->stats.written_bytes, v.width)) return VS_OVERFLOW;
            copy_element(p, slot, v.width);
            arena->stats.written_bytes += v.width;
        } else copy_element(slot, p, v.width);
    }
    return VS_OK;
}

int32_t vq_storage_exchange(VStorageArena *arena, uint64_t id, uint64_t offset, uint64_t rows,
                            uint64_t columns, uint64_t leading, uint64_t transpose, uint64_t row,
                            uint64_t column, uint64_t scalar, uint64_t op, uint8_t slot[16]) {
    VStorageStatus status = exchange(arena, id, offset, rows, columns, leading, transpose,
                                     row, column, scalar, op, slot);
    if (status == VS_OK) return 0;
    fprintf(stderr, "uncaught exception: %s\n", vstorage_error(status));
    return 1;
}

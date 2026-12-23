/* The same operations in plain C, for prepared views. */
#include "arms.h"
#include <cblas.h>
#include <string.h>

void c_copy(const double *restrict source, double *restrict target, uint64_t rows, uint64_t columns,
            uint64_t source_leading, uint64_t target_leading) {
    if (source_leading == rows && target_leading == rows) {
        memcpy(target, source, rows * columns * sizeof(double));
        return;
    }
    for (uint64_t j = 0; j < columns; ++j)
        memcpy(target + j * target_leading, source + j * source_leading, rows * sizeof(double));
}

void c_transpose(const double *restrict source, double *restrict target, uint64_t rows, uint64_t columns,
                 uint64_t source_leading, uint64_t target_leading) {
    for (uint64_t j = 0; j < columns; ++j)
        for (uint64_t i = 0; i < rows; ++i) target[j * target_leading + i] = source[i * source_leading + j];
}

void c_multiply(const double *left, const double *right, double *output, uint64_t n) {
    const int order = (int)n;
    cblas_dgemm(CblasColMajor, CblasNoTrans, CblasNoTrans, order, order, order, 1, left, order, right, order, 0,
                output, order);
}

uint32_t c_view(uint64_t capacity, uint64_t offset, uint64_t rows, uint64_t columns, uint64_t leading) {
    const uint64_t limit = INT64_MAX;
    if (rows > INT32_MAX || columns > INT32_MAX || leading > INT32_MAX || leading < 1 || leading < rows ||
        offset > capacity) return 4;
    if (columns && rows > limit / 8 / columns) return 5;
    if (!rows || !columns) return 0;
    if (offset % 8) return 4;
    const uint64_t column = rows * 8, last = columns - 1, stride = leading * 8;
    if (last && stride > limit / last) return 5;
    const uint64_t body = last * stride;
    if (offset > limit - column || body > limit - column - offset) return 5;
    return offset + column + body > capacity ? 4 : 0;
}
